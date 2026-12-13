"""End-to-end, small-input verifier for the prime-field discrete log note.

For example
    python3 verify_dlog.py 7 2 4 --digits 2 --trace
    python3 verify_dlog.py 3 2 2 --digits 1 --mode grid --mesh 2 --support 8

The code saves the small CRT residues to compare two reconstructions.
It intentionally uses experimental quadrature parameters and certifies
each actual rounding by interval arithmetic. See README.md for scope.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import count, product
from math import prod

from flint import acb, arb, ctx, fmpq as Q

from digit_arithmetic import balanced_digits, lift_coefficients, prefix_boxes, trial_prime
from gaussian_boxes import Parameters, box_sum
from theta_lattice import unit


def auxiliary_primes(p, bases, bound):
    """Stop when the product exceeds four times the certified upper bound."""
    combined = 1
    for r in count(3, 2):
        if r != p and all(v % r for v in bases) and trial_prime(r):
            yield r
            combined *= r
            if combined > 4 * bound:
                return


def power_table(r):
    """Exhaustive generator search in the auxiliary field, with no factoring."""
    for w in range(2, r):
        logs, x = {}, 1
        while x not in logs:
            logs[x] = len(logs)
            x = x * w % r
        if len(logs) == r - 1:
            return w, logs
    raise ValueError("expected an odd prime")


def crt_full(residues):
    """Ordinary incremental CRT. Used only as a cross-check in this verifier."""
    current, modulus = 0, 1
    for r, value in residues:
        a = (value - current) * pow(modulus, -1, r) % r
        current += modulus * a
        modulus *= r
    return current, modulus


def crt_mod_p(p, residues):
    """CRT modulo p from reduced a_r, assuming the lift is < prod(r)/4.

    The proof's space-bounded version regenerates the primes on every scan.
    This finite check keeps the already computed list for easier inspection.
    """
    places = (8 * len(residues) - 1).bit_length()
    scale = 1 << places
    fractional_sum, result, modulus = 0, 0, 1
    for r, value in residues:
        cofactor_p, cofactor_r = 1, 1
        for other, _ in residues:
            if other != r:
                cofactor_p = cofactor_p * other % p
                cofactor_r = cofactor_r * other % r
        a = value * pow(cofactor_r, -1, r) % r
        fractional_sum += (scale * a) // r
        result = (result + a * cofactor_p) % p
        modulus = modulus * r % p
    quotient = (fractional_sum + scale // 2) // scale
    return (result - quotient * modulus) % p


@dataclass(frozen=True)
class PrefixResult:
    count: int
    lifted: int
    residues: tuple
    histograms: dict


class Verifier:
    def __init__(self, p, g, h, digits=None, parameters=None):
        # The theorem is for promised-prime input. Catch small input mistakes.
        if p < 2 or (p <= 10**6 and not trial_prime(p)):
            raise ValueError("p must be prime")
        if not (0 < g < p and 0 < h < p):
            raise ValueError("g and h must be in the range 1,...,p-1")
        self.p, self.g, self.h = p, g, h
        n = (p - 1).bit_length()
        if digits is None:
            digits = balanced_digits(n)
        if not 1 <= digits <= n:
            raise ValueError("invalid digit count")
        self.d = digits
        self.base = 1 << ((n + digits - 1) // digits)
        self.parameters = parameters or Parameters("pairs")
        self.lift = lift_coefficients(p, g, h, self.base, digits)
        self.stats = Counter()
        self.runs = {}
        self.max_error = arb(0)
        self.max_weighted_error = arb(0)

    def frequency(self, matrix, linear, box):
        """One positive-frequency sum with its certified enclosure."""
        return box_sum(matrix, linear, box, self.parameters, self.stats)

    def histogram(self, r, w, matrix, linear, box):
        """Recover all counts by a certified inverse DFT.

        Frequencies t and q-t are conjugates. t=0 is just the box size.
        Each bucket is rounded separately *before* boxes are combined.
        """
        q = r - 1
        size = prod(hi - lo for lo, hi in box)
        frequencies = []
        for t in range(1, q // 2 + 1):
            a = tuple(tuple(Q(t * x % q, q) for x in row) for row in matrix)
            c = tuple(Q(t * x % q, q) for x in linear)
            z = self.frequency(a, c, box)
            if 2 * t == q and 0 not in z.imag:
                raise ArithmeticError("Nyquist frequency should be real")
            frequencies.append(z)
        bins = []
        for s in range(q):
            total = arb(size)
            for t, z in enumerate(frequencies, 1):
                multiplicity = 1 if 2 * t == q else 2
                total += multiplicity * (unit(Q(-t * s, q)) * z).real
            value = total / q
            integer = value.unique_fmpz()
            if integer is None or integer < 0 or not (abs(value - integer) < Q(1, 4)):
                raise ArithmeticError(
                    f"uncertified bucket s={s} mod {q}: {value.str(8)}. "
                    "Refine the window, --radius2 or --bits."
                )
            self.max_error = self.max_error.max(abs(value - integer).upper())
            self.stats["buckets"] += 1
            bins.append(int(integer))
        if sum(bins) != size:
            raise ArithmeticError("count conservation failed")
        if self.parameters.mode != "quadrature":
            # Independently apply the weighted DFT used for the time bound.
            # The equality is checked over Z before taking the residue mod r.
            weights = tuple(pow(w, s, r) for s in range(q))
            numerator = arb(size * sum(weights))
            for t, z in enumerate(frequencies, 1):
                multiplier = 1 if 2 * t == q else 2
                transform = sum((f * unit(Q(-t * s, q))
                                 for s, f in enumerate(weights)), acb(0))
                numerator += multiplier * (transform * z).real
            value = numerator / q
            integer = value.unique_fmpz()
            if (integer is None or integer != sum(a*b for a, b in zip(bins, weights))
                    or not abs(value - integer) < Q(1, 4)):
                raise ArithmeticError(
                    f"uncertified weighted DFT mod {r}: {value.str(8)}. "
                    "Refine the grid, --radius2 or --bits."
                )
            self.stats["weighted"] += 1
            self.max_weighted_error = self.max_weighted_error.max(
                abs(value - integer).upper()
            )
        return tuple(bins)

    def prefix(self, stop):
        if not 0 <= stop <= self.p - 1:
            raise ValueError("invalid prefix")
        if stop == 0:
            return PrefixResult(0, 0, (), {})
        if stop in self.runs:
            return self.runs[stop]
        p, m = self.p, self.p - 1
        boxes = tuple(x + y for x, y in product(
            prefix_boxes(stop, self.base, self.d), prefix_boxes(m, self.base, self.d)
        ))
        bound = sum(self.lift.upper_bound(box) for box in boxes)
        residues, histograms = [], {}
        for r in auxiliary_primes(p, self.lift.bases(), bound):
            w, logs = power_table(r)
            matrix, linear = self.lift.logs_mod(r, logs)
            counts = [0] * (r - 1)
            for box in boxes:
                bins = self.histogram(r, w, matrix, linear, box)
                counts = [x + y for x, y in zip(counts, bins)]
            value = sum(c * pow(w, s, r) for s, c in enumerate(counts)) % r
            histograms[r] = tuple(counts)
            residues.append((r, value))
        z, modulus = crt_full(residues)
        reduced = crt_mod_p(p, residues)
        if modulus <= 4 * bound or z > bound or z % p != reduced:
            raise ArithmeticError("inconsistent CRT reconstruction")
        number = reduced * pow(m, -1, p) % p
        if number > stop:
            raise ArithmeticError("impossible solution count")
        self.runs[stop] = PrefixResult(number, z, tuple(residues), histograms)
        return self.runs[stop]

    def solve(self):
        if self.p == 2:
            return 0
        lo, hi = 0, self.p - 1
        if not self.prefix(hi).count:
            return None
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if self.prefix(mid).count:
                hi = mid
            else:
                lo = mid
        if pow(self.g, hi - 1, self.p) != self.h:
            raise ArithmeticError("recovered exponent does not verify")
        return hi - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--digits", type=int)
    parser.add_argument("--mode", choices=("grid", "hybrid", "pairs", "quadrature"),
                        default="pairs")
    parser.add_argument("--mesh", type=int, default=4)
    parser.add_argument("--support", type=int, default=16)
    parser.add_argument("--order", type=int, default=5)
    parser.add_argument("--panels", type=int, default=1)
    parser.add_argument("--radius2", type=int, default=24)
    parser.add_argument("--bits", type=int, default=160)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    if args.bits < 32:
        parser.error("use at least 32 bits for the interval experiment")
    ctx.prec = args.bits
    parameters = Parameters(args.mode, radius2=args.radius2, mesh=args.mesh,
                            support=args.support, order=args.order, panels=args.panels)
    solver = Verifier(args.p, args.g, args.h, args.digits, parameters)
    print(f"p={args.p}, g={args.g}, h={args.h}, d={solver.d}, "
          f"B={solver.base}, mode={args.mode}, bits={ctx.prec}", flush=True)
    answer = solver.solve()
    for stop, result in solver.runs.items():
        print(f"U={stop}: C={result.count}, Z={result.lifted}, "
              f"primes={[r for r, _ in result.residues]}")
        if args.trace:
            for r, value in result.residues:
                print(f"  r={r}, N={result.histograms[r]}, Z mod r={value}")
    print("checks:", dict(solver.stats))
    print("max certified bucket error:", solver.max_error.str(8))
    if solver.stats["weighted"]:
        print("max certified weighted error:", solver.max_weighted_error.str(8))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
