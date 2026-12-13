"""Independent direct checks for small prime fields.

Only this test driver expands the original index rectangle. It checks
individual residues and histograms, not just the final discrete log.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import product
from math import prod

from flint import ctx

from gaussian_boxes import Parameters
from digit_arithmetic import trial_prime
from dlog import PrimeLog
from verify_dlog import Verifier


def direct_lift(p, g, h, base, digits, stop):
    """Literal definition of each positive integer summand."""
    def expand(x):
        sequence = []
        for _ in range(digits):
            x, v = divmod(x, base)
            sequence.append(v)
        if x:
            raise ArithmeticError("digit overflow in reference calculation")
        return sequence

    for i in range(stop):
        for j in range(p - 1):
            x, y = expand(i), expand(j)
            number = prod(pow(h, -(base**b), p)**t for b, t in enumerate(y))
            for a, s in enumerate(x):
                for b, t in enumerate(y):
                    number *= pow(g, base**a * base**b, p)**(s*t)
            if number % p != pow(g, i*j, p) * pow(h, -j, p) % p:
                raise ArithmeticError("a lifted term does not reduce correctly")
            yield number


@lru_cache(maxsize=1024)
def reference_powers(r):
    # Enumerate all powers for each candidate independently of the solver.
    for w in range(2, r):
        cycle = tuple(pow(w, s, r) for s in range(r - 1))
        if len(set(cycle)) == r - 1:
            return cycle
    raise ValueError("no generator")


def check_instance(p, g, h, digits=None, parameters=None, all_prefixes=False, with_fixed=False):
    with ctx.workprec(160):
        verifier = Verifier(p, g, h, digits, parameters)
        answer = verifier.solve()
        solutions = [j for j in range(p - 1) if pow(g, j, p) == h]
        if answer != (solutions[0] if solutions else None):
            raise AssertionError((p, g, h, "wrong least exponent"))
        if all_prefixes and p > 2:
            for stop in range(1, p):
                verifier.prefix(stop)
        for stop, result in verifier.runs.items():
            case = (p, g, h, stop)
            terms = tuple(direct_lift(p, g, h, verifier.base, verifier.d, stop))
            total = sum(terms)
            if total != result.lifted or result.count != sum(j < stop for j in solutions):
                raise AssertionError((case, "incorrect lift or count"))
            for r, residue in result.residues:
                if total % r != residue:
                    raise AssertionError((case, r, "wrong residue"))
                counts = Counter(t % r for t in terms)
                bins = tuple(counts[u] for u in reference_powers(r))
                if bins != result.histograms[r]:
                    raise AssertionError((case, r, "wrong exponent histogram"))
        summary = verifier.stats.copy()
        summary.update(cases=1, prefixes=len(verifier.runs), solved=int(answer is not None))
        if with_fixed:
            fixed = PrimeLog(p, g, h)
            if fixed.d != verifier.d or fixed.solve() != answer:
                raise AssertionError((p, g, h, "inconsistent fixed-point solver"))
            done = {u for u, _, _ in fixed.trace}
            for u in verifier.runs:
                if u not in done:
                    fixed.prefix(u)
            for u, zmod, number in fixed.trace:
                expected = verifier.prefix(u)
                if zmod != expected.lifted % p or number != expected.count:
                    raise AssertionError((p, g, h, u, "inconsistent fixed-point prefix"))
            summary.update(fixed_cases=1, fixed_prefixes=len(fixed.trace),
                           fixed_weighted=fixed.stats["weighted"])
        return summary


def _check_triple(inputs):
    p, g, h, all_prefixes, with_fixed = inputs
    return check_instance(p, g, h, all_prefixes=all_prefixes, with_fixed=with_fixed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=7, help="largest prime to include")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--all-prefixes", action="store_true")
    parser.add_argument("--with-fixed", action="store_true",
                        help="also check the streaming fixed-point algorithm")
    args = parser.parse_args()
    if args.through < 2 or args.workers < 1:
        parser.error("expected --through >= 2 and --workers >= 1")
    combined = Counter()
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        for p in filter(trial_prime, range(2, args.through + 1)):
            subtotal = Counter()
            inputs = ((p, g, h, args.all_prefixes, args.with_fixed)
                      for g, h in product(range(1, p), repeat=2))
            for counts in executor.map(_check_triple, inputs):
                subtotal.update(counts)
            print("p =", p, dict(sorted(subtotal.items())), flush=True)
            combined.update(subtotal)
    print("all checks passed", dict(sorted(combined.items())))


if __name__ == "__main__":
    main()
