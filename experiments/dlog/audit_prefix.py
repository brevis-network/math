"""Independent finite checks for the continuous prefix algorithm.

--fields uses direct evaluation solely for the scalar value at each root.
It runs the full solver and all prefixes on every nonzero input pair in
each specified field. The complete check may need several minutes.

--schedule counts the exact integration cells for a sample digit box by
a generating polynomial, with no lattice enumeration or numerical solve.
"""

import argparse
from collections import Counter
from itertools import product
from math import isqrt

from flint import fmpz_poly

from continuous_prefix import ContinuousBlockLog, accelerated_digits, slab_width
from digit_arithmetic import prefix_boxes
from dlog import Precision, ceil_log2
from test_extension import field_power_table, literal_scalar, units


FIELDS = {
    2: (2, (0,)),
    3: (3, (0,)),
    4: (2, (1, 1)),
    5: (5, (0,)),
    7: (7, (0,)),
    8: (2, (1, 1, 0)),
    9: (3, (2, 0)),
    11: (11, (0,)),
    13: (13, (0,)),
}


def audit_field(q):
    p, rule = FIELDS[q]
    values = units(p, rule)
    result = Counter()
    for g in values:
        powers = field_power_table(p, rule, g)
        for h in values:
            solver = ContinuousBlockLog(p, rule, g, h, scalar=literal_scalar)
            expected = powers.index(h) if h in powers else None
            answer = solver.solve()
            if answer != expected:
                raise ArithmeticError(("wrong answer", q, g, h, answer, expected))
            if any(c != powers[:u].count(h) for u, c in solver.trace):
                raise ArithmeticError(("incorrect bisection count", q, g, h))
            if solver.prefix(0) != 0:
                raise ArithmeticError("nonempty count at zero")
            result["cases"] += 1
            result["soluble"] += answer is not None
            for u in range(1, q):
                value = solver.prefix(u)
                if value != powers[:u].count(h):
                    raise ArithmeticError(("wrong prefix count", q, g, h, u, value))
                result["prefixes"] += 1
                result["positive_multiple_of_p"] += value > 0 and value % p == 0
            for key in ("blocks", "lll_calls", "root_evaluations", "nonconstant_coordinates",
                        "shifted"):
                result[key] += solver.stats[key]
            for key in ("max_block_bits", "max_cap"):
                result[key] = max(result[key], solver.stats[key])
    if result["cases"] != (q-1)**2 or result["prefixes"] != (q-1)**3:
        raise ArithmeticError("incomplete coverage")
    return dict(sorted(result.items()))


def count_schedule(box, params):
    """Count families by number of fine axes, then count integer cells.

    Each long axis contributes 1 + (4J) z to the family polynomial.
    Every coarse axis consumes one unit of the endpoint budget. With f
    fine axes, sum the low coefficients of (sum_{k>=1} z^(k*k))^(2f).
    """
    if len(box) != params.dimension:
        raise ValueError("inconsistent dimension")
    delta = slab_width(params)
    cutoff = 1 << ((params.width_bits+1)//2)
    distribution = fmpz_poly([1])
    for lo, hi in box:
        if not lo < hi:
            raise ValueError("nonempty interval required")
        length = hi-lo
        if length <= params.first:
            distribution *= length
        else:
            depth = ceil_log2(2*cutoff*length)
            distribution *= fmpz_poly([1, 4*depth])
    budget = 1024*params.lam
    cap = budget//(delta*delta)
    sq = fmpz_poly()
    for k in range(1, isqrt(cap)+1):
        sq[k*k] = 1
    pair = sq.mul_low(sq, cap+1)
    series = fmpz_poly([1])
    total = 0
    for f, multiplicity in enumerate(distribution):
        coarse = distribution.degree()-f
        limit = (budget-coarse)//(delta*delta)
        if f:
            series = series.mul_low(pair, cap+1)
        total += int(multiplicity)*int(sum(series.truncate(limit+1)))
    return dict(families=int(sum(distribution)), subboxes=total,
                long_axes=distribution.degree(), delta=delta, lam=params.lam,
                cutoff=params.first, endpoint_budget=budget)


def schedule_example():
    """One possible pair of prefix boxes, with an illustrative b=n+2."""
    n = 64
    d = accelerated_digits(n)
    base = 1 << ((n+d-1)//d)
    last = tuple(prefix_boxes((1 << n)-1, base, d))[-1]
    box = last+last
    params = Precision(n+2, 2*d)
    return dict(n=n, d=d, B=base, b=params.b, lengths=[hi-lo for lo, hi in box],
                **count_schedule(box, params))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--fields", type=int, choices=tuple(FIELDS), nargs="+")
    parser.add_argument("--schedule", action="store_true")
    args = parser.parse_args()
    if args.schedule or not args.fields:
        print("Exact schedule count", schedule_example(), flush=True)
    for q in args.fields or ():
        print("Literal scalar check", q, audit_field(q), flush=True)


if __name__ == "__main__":
    main()
