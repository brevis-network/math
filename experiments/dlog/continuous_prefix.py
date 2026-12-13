"""Discrete logarithms in a polynomial basis by streamed prefix counts.

Run from this directory with assertions enabled, for example

    python3 -B continuous_prefix.py 2 1,1 0,1 1,1 --trace
    python3 -B continuous_prefix.py 7 0 2 3 --trace

The conservative continuous branch is extremely expensive. The examples
above use the fixed-point short-interval branch with actual lattice sums.
"""

import argparse
from collections import deque
from dataclasses import replace
from itertools import product
from math import isqrt

from flint import fmpq as Q
from accelerated import Axis, accelerated_digits, contribution, leaves, proof_degree
from dlog import ceil_log2, fixed_box, prime_residue
from dyadic import rounded_shift
from extension import lift_data
from extension_block import BlockPrefixLog


def slab_width(params):
    """Return floor(sqrt(lambda/(2D))) using integer arithmetic."""
    D = params.dimension
    if D < 1 or params.lam < 2*D:
        raise ValueError("need D > 0 and lambda >= 2D")
    return isqrt(params.lam // (2*D))


def continuous_axes(lo, hi, params):
    """One coarse integral and four signed corrections per finer scale.

    A fine Axis here denotes a family of rectangles. Its spans are the
    first cell on each half-line. Only subdivide() chooses actual cells
    after collecting the shared squared-endpoint budget across all axes.
    """
    length = hi-lo
    if length <= 0:
        raise ValueError("nonempty interval required")
    a, b = Q(2*lo-1, 2), Q(2*hi-1, 2)
    yield Axis(Q(length), a, ((0, 1),), 1)
    cutoff = 1 << ((params.width_bits+1)//2)
    depth = ceil_log2(2*cutoff*length)
    delta = slab_width(params)
    initial = ((0, delta), (0, delta))
    for j in range(1, depth+1):
        width = Q(length, 1 << j)
        for ref, sign in ((a, 1), (b, -1)):
            for direction in (1, -1):
                yield Axis(width, ref, initial, direction, sign*direction)


def axis_choices(interval, params):
    """Short intervals have one narrow Gaussian per integer and no integral."""
    lo, hi = interval
    if hi <= lo:
        raise ValueError("nonempty interval required")
    if hi-lo <= params.first:
        width = Q(1, 1 << params.width_bits)
        for j in range(lo, hi):
            yield Axis(width, Q(j))
    else:
        yield from continuous_axes(lo, hi, params)


def positive_indices(size, limit, stats=None):
    """Stream k in positive integers with sum(k_i**2) <= limit.

    Keep one path only. After choosing an index reserve one unit for every
    unseen coordinate. Every accepted prefix therefore extends to an output,
    and the first failed choice at each prefix ends that loop.
    """
    if size < 0:
        raise ValueError("negative dimension")
    if limit < size:
        return
    if not size:
        yield ()
        return
    indices = [0]*size
    budget = [limit]*size
    i = 0
    while i >= 0:
        indices[i] += 1
        left = budget[i]-indices[i]**2
        if left < size-i-1:
            indices[i] = 0
            i -= 1
            continue
        if stats is not None:
            stats["cell_prefixes"] += 1
        if i+1 == size:
            yield tuple(indices)
        else:
            i += 1
            budget[i] = left


def subdivide(family, params, stats=None):
    """Retain cells whose upper endpoints have squared norm <= 1024*lambda."""
    if len(family) != params.dimension:
        raise ValueError("axis count does not equal D")
    delta = slab_width(params)
    coarse = sum(len(a.spans) == 1 for a in family)
    size = 2*sum(a.fine for a in family)
    limit = (1024*params.lam-coarse)//(delta*delta)
    if stats is not None:
        stats["families"] += 1
    for indices in positive_indices(size, limit, stats):
        it = iter(indices)
        axes = []
        for a in family:
            if a.fine:
                i, j = next(it), next(it)
                spans = (((i-1)*delta, i*delta), ((j-1)*delta, j*delta))
                a = replace(a, spans=spans)
            axes.append(a)
        if stats is not None:
            stats["subboxes"] += 1
        yield tuple(axes)


def groups(box, params, stats=None):
    """Separate scale/sign choices from the joint half-line subdivision.

    product retains just the individual one-dimensional choice lists.
    Its inputs contain neither the subboxes nor lists of their endpoints.
    """
    if len(box) != params.dimension:
        raise ValueError("box dimension does not equal D")
    for family in product(*(axis_choices(axis, params) for axis in box)):
        yield from subdivide(family, params, stats)


def continuous_box(matrix, linear, box, params, stats):
    """Compute two signed numerators, each with denominator 2**(110*lambda)."""
    if len(box) != 2*len(linear) or len(box) != params.dimension:
        raise ValueError("inconsistent dimension")
    if any(hi <= lo for lo, hi in box):
        raise ValueError("nonempty intervals required")
    if all(hi-lo <= params.first for lo, hi in box):
        stats["short_boxes"] += 1
        return fixed_box(matrix, linear, box, params, stats)

    lam = params.lam
    stats["continuous_boxes"] += 1
    re = im = 0
    for axes in groups(box, params, stats):
        for leaf in leaves(matrix, linear, axes, 4096*lam, stats):
            degree = proof_degree(leaf, lam)
            a, b = contribution(leaf, degree, 256*lam, 128*lam)
            re += a
            im += b
    return rounded_shift(re, 18*lam), rounded_shift(im, 18*lam)


def continuous_residue(n, point, boxes, r, stats):
    """Apply the existing weighted Fourier inversion with the new evaluator."""
    return prime_residue(n, point, boxes, r, stats, box_evaluator=continuous_box)


class ContinuousBlockLog(BlockPrefixLog):
    """Prefix search with block reconstruction and the continuous schedule.

    Inputs are a prime p, the coefficients of Y**m = sum(rule[i]*Y**i)
    irreducible modulo p, and two nonzero field elements. All coefficients
    are canonical, in increasing degree order. Degree one covers F_p.
    The optional scalar argument is for comparison tests.
    """

    def __init__(self, p, rule, g, h, *, scalar=continuous_residue):
        super().__init__(p, rule, g, h, scalar=scalar)
        # Keep the trace bounded even when a caller tests all Q prefixes.
        self.trace = deque(maxlen=self.n+1)
        d = accelerated_digits(self.n)
        if d != self.d:
            self.d = d
            self.base = 1 << ((self.n+d-1)//d)
            self.data = lift_data(g, h, self.rule, self.q, self.base, d)

    def prefix(self, u):
        count = super().prefix(u)
        self.trace.append((u, count))
        return count


def _vector(argument):
    try:
        return tuple(int(x) for x in argument.split(","))
    except ValueError as error:
        raise argparse.ArgumentTypeError("use comma-separated integer coefficients") from error


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("p", type=int)
    for name in ("rule", "g", "h"):
        parser.add_argument(name, type=_vector)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--prefix", type=int, help="compute one prefix count instead of solving")
    args = parser.parse_args()
    solver = ContinuousBlockLog(args.p, args.rule, args.g, args.h)
    value = solver.solve() if args.prefix is None else solver.prefix(args.prefix)
    if args.trace:
        print(f"Q={solver.q}, n={solver.n}, d={solver.d}, B={solver.base}")
        print("prefix counts", list(solver.trace))
        print(dict(sorted(solver.stats.items())))
    print("least x" if args.prefix is None else "count",
          value if value is not None else "no solution")


if __name__ == "__main__":
    main()
