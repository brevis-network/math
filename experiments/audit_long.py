"""A large, genuinely two-dimensional test of the compressed box sum.

Example: python3 audit_long.py --workers 4

The main calculation never loops over the two original intervals. A
separate reference uses one geometric sum per y, with independent Acb
intervals. The full input box contains more than two trillion points.
For --complement the independent reference uses character orthogonality
to evaluate a small complementary rectangle in two different orders.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from math import gcd

from flint import acb, arb, ctx, fmpq as Q

from gaussian_boxes import Parameters, window
from theta_lattice import gaussian_sum


@dataclass(frozen=True)
class Rectangle:
    x: int
    y: int
    denominator: int
    alpha: int
    beta: int
    bits: int
    parameters: Parameters


STANDARD = Rectangle(
    2**21 + 59, 2**20 + 33, 2**43 + 165, 3_514_106_831_203, 5_308_932_170_257, 160,
    Parameters("grid", mesh=4, support=24, mask_bits=128, radius2=36),
)
WIDE = Rectangle(
    2**64 + 133, 2**20 + 33, 2**89 - 1,
    382_544_510_156_372_549_619_366_272, 237_196_880_815_367_282_381_930_563, 240,
    Parameters("grid", mesh=8, support=72, mask_bits=232, radius2=64),
)
_PERIOD = 2**48 - 59
COMPLEMENT = Rectangle(
    _PERIOD - 100_003, _PERIOD - 70_001, _PERIOD,
    183_216_329_724_217, 272_874_458_899_544, 256,
    Parameters("grid", mesh=8, support=72, mask_bits=256, radius2=64),
)


def serialize(x):
    """Transfer enclosing dyadic endpoints without a decimal conversion."""
    return tuple(tuple(map(int, side.man_exp())) for side in (x.lower(), x.upper()))


def deserialize(bounds):
    return arb(bounds[0]).union(arb(bounds[1]))


def partial(inputs):
    case, offset, stride = inputs
    ctx.prec = case.bits
    xs, _ = window((0, case.x), case.parameters)
    ys, _ = window((0, case.y), case.parameters)
    matrix = ((Q(case.alpha, case.denominator),),)
    linear = (Q(case.beta, case.denominator),)
    total, stats = acb(0), Counter()
    for u in xs[offset::stride]:
        for v in ys:
            total += u.weight * v.weight * gaussian_sum(
                matrix, linear, (u.width, v.width), (u.center, v.center),
                case.parameters.radius2, stats
            )
    return serialize(total.real), serialize(total.imag), stats


def geometric_check(case, *, complement=False, reverse=False):
    """Independent reference with one loop and one geometric progression.

    For a unit alpha modulo q and positive X,Y <= q, the rectangle sum
    on [0,X) x [0,Y) equals the sum on [X,q) x [Y,q) plus q exactly when
    the unique zero of alpha*x+beta modulo q is below X. This follows by
    inclusion-exclusion and orthogonality on a complete period.
    """
    q = case.denominator

    def exponential(numerator):
        return acb(Q(2 * (numerator % q), q)).exp_pi_i()

    def progression(t, count):
        t %= q
        return count if not t else (1-exponential(t*count)) / (1-exponential(t))

    if complement:
        if not (0 < case.x <= q and 0 < case.y <= q and gcd(q, case.alpha) == 1):
            raise ValueError("complement requires one period and an invertible coefficient")
        zero = -case.beta * pow(case.alpha, -1, q) % q
        initial = q if zero < case.x else 0
        x0, x1, y0, y1 = case.x, q, case.y, q
    else:
        initial = x0 = y0 = 0
        x1, y1 = case.x, case.y

    with ctx.workprec(case.bits + 32):
        total = acb(initial)
        if reverse:
            for x in range(x0, x1):
                t = (case.alpha*x + case.beta) % q
                total += exponential(t*y0) * progression(t, y1-y0)
        else:
            for y in range(y0, y1):
                t = case.alpha * y % q
                total += exponential(case.beta*y + t*x0) * progression(t, x1-x0)
        return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    large = parser.add_mutually_exclusive_group()
    large.add_argument("--wide", action="store_true",
                       help="use an interval longer than 2^64 (much slower)")
    large.add_argument("--complement", action="store_true",
                       help="two long axes with strong cancellation (much slower)")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("use one or more workers")
    case = COMPLEMENT if args.complement else (WIDE if args.wide else STANDARD)
    ctx.prec = case.bits
    xs, x_error = window((0, case.x), case.parameters)
    ys, y_error = window((0, case.y), case.parameters)
    loss = x_error*case.y + y_error*case.x + x_error*y_error
    period = case.denominator // gcd(case.alpha, case.denominator)
    print("box size:", case.x*case.y, "period in x at y=1:", period, flush=True)
    print("Gaussian products:", len(xs)*len(ys), "window error:", loss.str(16), flush=True)
    reference = geometric_check(case, complement=args.complement)
    print("independent geometric reference:", reference.str(35), flush=True)
    if args.complement:
        other = geometric_check(case, complement=True, reverse=True)
        if not reference.overlaps(other):
            raise ArithmeticError("mismatched geometric references")
        print("reverse geometric reference:", other.str(35), flush=True)
    total, stats = acb(0), Counter()
    chunks = max(16, args.workers * 8)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        work = ((case, i, chunks) for i in range(chunks))
        for j, (re, im, counts) in enumerate(pool.map(partial, work), 1):
            total += acb(deserialize(re), deserialize(im))
            stats.update(counts)
            if (j*8) % chunks == 0:
                print(f"completed {j}/{chunks} chunks", flush=True)
    if stats["theta"] != len(xs)*len(ys):
        raise ArithmeticError("not all Gaussian products were summed")
    spill = arb(0, loss.upper())
    result = total + acb(spill, spill)
    print("lattice computation without window uncertainty:", total.str(35))
    print("absolute difference before window uncertainty:", abs(total-reference).str(12))
    print("certified interval:", result.str(40))
    print("work:", dict(sorted(stats.items())))
    if not (result.contains(reference) and abs(result-reference) < Q(1, 4)):
        raise ArithmeticError("failed the long-box interval check")
    if args.complement and not result.contains(other):
        raise ArithmeticError("failed the reverse long-box interval check")
    print("certified large-box comparison passed")


if __name__ == "__main__":
    main()
