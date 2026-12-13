"""Integer-ball logarithms with a linear precision schedule for shell extraction.

The long and short y sums, modular reconstruction and search are shared
with ball.py. Only the x-shell rates and the interpolation arithmetic
change. Both interpolation nodes and weights have dyadic denominators.

    python3 linear_shell.py 11 2 7 --trace
    python3 linear_shell.py 7 2 4 --integer
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import prod

from flint import arb, ctx, fmpq as Q, fmpz

from ball import BallLog, ball_size, ceil_sqrt_ratio, nearest_dyadic, sample_value
from dlog import Precision
from dyadic import gaussian_fixed, round_ratio, rounded_shift


@dataclass(frozen=True)
class LinearPlan:
    start: int
    denominator: int
    precision: int
    weight_bits: int

    @classmethod
    def make(cls, N, b):
        if N < 0 or b < 4 or N+1 > 1 << (2*b):
            raise ValueError("the linear shell bounds require b>=4 and N+1<=2^(2b)")
        L = ceil_sqrt_ratio(7*b, 1)
        return cls(L, L*(N+1), 58*b*(N+1), 32*b)

    def rate(self, j):
        return self.start + Q(j, self.denominator)


def powers_of_two_quotient(x, bits):
    """Convert a dyadic rational to an exact integer on the specified grid."""
    a, b = divmod(1 << bits, int(x.q))
    if b:
        raise ArithmeticError("sample outside the fixed-point grid")
    return a*int(x.p)


def node(rate, bits, integer):
    energy = rate*rate
    if not integer:
        with ctx.workprec(bits+48):
            try:
                return nearest_dyadic((-arb.pi()*energy).exp(), bits)
            except ArithmeticError:
                pass
    return gaussian_fixed(energy, bits)


def weight_numerators(nodes, scale, bits):
    """Round each Lagrange weight at one from an exact integer quotient."""
    # Use FLINT for the products and Euclidean divisions. Intermediate
    # operands have O(number of nodes * sample precision) bits.
    nodes = tuple(map(fmpz, nodes))
    scale = fmpz(scale)
    common = prod(scale-z for z in nodes)
    for i, x in enumerate(nodes):
        numerator = common//(scale-x)
        denominator = prod(x-y for j, y in enumerate(nodes) if i != j)
        if denominator < 0:
            numerator, denominator = -numerator, -denominator
        yield int(round_ratio(numerator << bits, denominator))


@lru_cache(maxsize=128)
def linear_nodes(N, b, integer=False):
    plan = LinearPlan.make(N, b)
    bits = plan.precision+4
    scale = 1 << bits
    nodes = tuple(node(plan.rate(i), bits, integer) for i in range(N+1))
    if not (nodes[-1] > 0 and nodes[0] < 1 << (bits-27*b)):
        raise ArithmeticError("interpolation nodes outside the small interval")
    if any((x-y)*(N+1) < 1 << (bits-55*b-1) for x, y in zip(nodes, nodes[1:])):
        raise ArithmeticError("insufficient node separation")
    weights = tuple(weight_numerators(nodes, scale, plan.weight_bits))
    return nodes, weights


def linear_frequency(matrix, linear, box, N, b, stats, *, integer=False, use_gaussians=False):
    """Return real and imaginary numerators with denominator 2^(24b+2)."""
    k = len(matrix)
    if (not k or 2*k+1 > 1 << b or len(linear) != len(box)
            or any(len(row) != len(linear) for row in matrix)):
        raise ValueError("invalid dimensions for a signed-ball frequency")
    plan = LinearPlan.make(N, b)
    volume = prod(hi-lo for lo, hi in box)
    if min(hi-lo for lo, hi in box) < 1 or 2*volume*ball_size(k, N) > 1 << (2*b):
        raise ValueError("the required coefficient bound would not follow from the volume")
    params = Precision(b, len(linear))
    _, weights = linear_nodes(N, b, integer)
    re = im = 0
    for j, weight in enumerate(weights):
        a, c = sample_value(matrix, linear, box, plan.rate(j), params,
                            plan.precision, integer, use_gaussians, stats)
        re += weight*powers_of_two_quotient(a, plan.precision+4)
        im += weight*powers_of_two_quotient(c, plan.precision+4)
    shift = plan.precision+4+plan.weight_bits-(24*b+2)
    stats["frequencies"] += 1
    return rounded_shift(re, shift), rounded_shift(im, shift)


class LinearBallLog(BallLog):
    def _one_frequency(self, matrix, linear, box, N, b):
        return linear_frequency(matrix, linear, box, N, b, self.stats,
                                integer=self.integer, use_gaussians=self.use_gaussians)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--integer", action="store_true")
    parser.add_argument("--gaussian-short", action="store_true")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    solver = LinearBallLog(args.p, args.g, args.h, integer=args.integer,
                           use_gaussians=args.gaussian_short)
    answer = solver.solve()
    if args.trace:
        print(solver.shape)
        for c, k, n, h, count in solver.trace:
            print(f"center={c}, rank={k}, radius2={n}, target={h}, matches={count}")
        print(dict(sorted(solver.stats.items())))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
