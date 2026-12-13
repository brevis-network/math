"""Run the prime-field checks using theta duplication after the first transform.

The auxiliary field, inverse DFT and CRT are shared with verify_dlog.py.
Instead of a second Poisson transform this uses duplication.py on the
original shifted lattice. All direct sums are independent checks.
"""

import argparse
from collections import Counter
from itertools import product
from math import prod

from flint import acb, arb, ctx, fmpq as Q

from audit_small import direct_lift
from duplication import dot, theta_fixed, theta_interval
from gaussian_boxes import Parameters, window
from verify_dlog import Verifier


def lattice_inputs(matrix, linear, widths, centers):
    """Return the lattice, shift and character in formula (19)."""
    d = len(matrix)
    s, t = widths[:d], widths[d:]
    basis = []
    for i, row in enumerate(matrix):
        u = tuple(Q(int(i == j)) / s[j] for j in range(d))
        basis.append(u + tuple(-a*b for a, b in zip(t, row)))
    for i in range(d):
        basis.append((Q(0),)*d + tuple(w*int(i == j) for j, w in enumerate(t)))
    c = tuple(-x/w for x, w in zip(centers[:d], s))
    c += tuple(-x*w for x, w in zip(linear, t))
    xi = (Q(0),)*d + tuple(-x/w for x, w in zip(centers[d:], t))
    return tuple(basis), c, xi


def literal_box(matrix, linear, box):
    d = len(matrix)
    axes = (range(lo, hi) for lo, hi in box)
    total = acb(0)
    for coords in product(*axes):
        x, y = coords[:d], coords[d:]
        phase = dot(linear, y) + sum(i * dot(row, y) for i, row in zip(x, matrix))
        total += acb(2*phase).exp_pi_i()
    return total


class DuplicationVerifier(Verifier):
    def __init__(self, p, g, h, digits=1, *, fixed=False, bits=64):
        super().__init__(p, g, h, digits=digits, parameters=Parameters("pairs"))
        self.fixed = fixed
        self.bits = bits
        self.terms = {}
        self.checked = {}
        self.work = Counter()

    def kernel(self, matrix, linear, widths, centers):
        key = (matrix, linear, widths, centers)
        if key not in self.terms:
            args = lattice_inputs(matrix, linear, widths, centers)
            value = theta_interval(*args, self.bits+16, self.work)
            if self.fixed:
                # The fixed-point routine is checked against its own
                # error target before using it for the weighted sum.
                x, y = theta_fixed(*args, self.bits)
                v = acb(Q(x, 1 << self.bits), Q(y, 1 << self.bits))
                if not abs(value-v) < Q(1, 1 << self.bits):
                    raise ArithmeticError("fixed-point duplication check failed")
                spill = arb(0, Q(1, 1 << self.bits))
                value = v + acb(spill, spill)
                self.work["fixed"] += 1
            self.terms[key] = prod(widths[self.d:]) * value
        return self.terms[key]

    def frequency(self, matrix, linear, box):
        key = (matrix, linear, box)
        self.work["frequency_calls"] += 1
        if key in self.checked:
            return self.checked[key]
        windows, errors = zip(*(window(interval, self.parameters) for interval in box))
        mass, loss = 1, arb(0)
        for (lo, hi), err in zip(box, errors):
            loss = loss*(hi-lo+err) + mass*err
            mass *= hi-lo
        if not loss < Q(1, 4):
            raise ArithmeticError("inadequate window")
        total = acb(0)
        for terms in product(*windows):
            widths = tuple(t.width for t in terms)
            centers = tuple(t.center for t in terms)
            total += prod(t.weight for t in terms)*self.kernel(matrix, linear, widths, centers)
        spill = arb(0, loss.upper())
        result = total + acb(spill, spill)
        check = literal_box(matrix, linear, box)
        if not result.contains(check):
            raise ArithmeticError("frequency interval misses the literal box")
        self.checked[key] = result
        return result


def example(p, g, h, digits=1, *, fixed=False, bits=64, all_prefixes=False):
    with ctx.workprec(max(160, bits+48)):
        verifier = DuplicationVerifier(p, g, h, digits, fixed=fixed, bits=bits)
        answer = verifier.solve()
        if all_prefixes and p > 2:
            for u in range(1, p):
                verifier.prefix(u)
        solutions = [i for i in range(p-1) if pow(g, i, p) == h]
        if answer != (solutions[0] if solutions else None):
            raise AssertionError("wrong least exponent")
        for u, data in verifier.runs.items():
            if data.count != sum(i < u for i in solutions):
                raise AssertionError("incorrect prefix count")
            if data.lifted != sum(direct_lift(p, g, h, verifier.base, digits, u)):
                raise AssertionError("incorrect lifted sum")
        return answer, verifier


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("p", "g", "h"):
        parser.add_argument(key, type=int)
    parser.add_argument("--digits", type=int, default=1)
    parser.add_argument("--bits", type=int, default=64)
    parser.add_argument("--fixed", action="store_true")
    parser.add_argument("--all-prefixes", action="store_true")
    args = parser.parse_args()
    if args.bits < 16:
        parser.error("use at least 16 bits for the interval run")
    result, v = example(**vars(args))
    for u, data in v.runs.items():
        print(f"U={u}, C={data.count}, Z={data.lifted}")
    print("DFT checks:", dict(sorted(v.stats.items())))
    print("distinct frequency sums:", len(v.checked))
    print("duplication checks:", dict(sorted(v.work.items())))
    print("maximum certified weighted error:", v.max_weighted_error.str(10))
    print("least x:", result if result is not None else "no solution")


if __name__ == "__main__":
    main()
