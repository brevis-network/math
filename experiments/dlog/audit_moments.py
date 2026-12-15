"""Enclose a whole mixed box using exact modular face moments.

The two presets repeat the long-axis examples of audit_mixed.py. No erf,
numerical quadrature or direct exponential sum is used to form the answer.
A reference is computed only after the enclosure is complete.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from functools import partial
from math import isqrt

from flint import acb, arb, ctx, fmpq as Q

from audit_mixed import retained_terms
from dlog import Precision, ceil_log2
from dyadic import rounded_shift
from continuous_prefix import slab_width
from modular_faces import moment_rows


@dataclass(frozen=True)
class Kernel:
    """A centered polynomial, with conjugate imaginary slopes identified."""
    real: tuple
    slope: Q
    low: Q
    high: Q

    @property
    def imag(self):
        # The imaginary part after centering is slope * (2*u-1).
        return tuple(tuple(self.slope * ((i+j == 1) - (i+j == 0))
                           for j in range(len(self.real))) for i in range(len(self.real)))

    @property
    def radius2(self):
        return ((self.high-self.low)/2)**2 + self.slope**2

    @property
    def center(self):
        return (self.low+self.high)/2


def center(term, minimum):
    """Bound the energy and the affine phase independently on the cell.

    minimum_energy in the shared traversal checks convexity in u and
    monotonicity in v. Thus the maximum occurs at u=0 or u=1, v=1.
    """
    r, im = term.real, term.imag
    if (len(r) not in (2, 3) or im[1][1] or (len(r) == 3 and any(im[2]))):
        raise ArithmeticError("expected an affine phase in the first variable")

    def energy(u):
        z = (1, u, 1)[:len(r)]
        return -sum(a*y*b for a, row in zip(z, r) for b, y in zip(z, row))

    maximum = max(energy(0), energy(1))
    if not 0 <= minimum <= maximum:
        raise ArithmeticError("invalid energy bounds")
    shifted = ((r[0][0]+(maximum+minimum)/2, *r[0][1:]), *r[1:])
    slope = im[0][1]
    angle = 2*term.phase + im[0][0] + slope
    return Kernel(shifted, abs(slope), minimum, maximum), angle, slope < 0


def cutoff(kernel, grid):
    """Bound the remainder along the segment from the center to q(x).

    Both endpoints have real part at most -low. After restoring the
    center exponential, the Taylor error through degree k-1 is at most
    exp(-pi*low) * (pi*radius)**k / k!. All comparisons use balls.
    """
    pi = arb.pi()
    arg = pi*arb(kernel.radius2).sqrt()
    amplitude = (-pi*kernel.low).exp()
    target = Q(1, 1 << (grid+4))

    def error(k):
        return amplitude*arg**k/arb.fac_ui(k)

    lo, hi = 0, 1
    while not error(hi) < target:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (hi+lo)//2
        if error(mid) < target:
            hi = mid
        else:
            lo = mid
    return hi-1, error(hi)


def midpoint_numerator(value, grid):
    """Round an Arb midpoint exactly, even on grids finer than ctx.prec."""
    mantissa, exponent = value.mid().man_exp()
    return rounded_shift(int(mantissa), -grid-int(exponent))


def modular_cell(kernel, grid):
    """Return integers within one unit per component on the 2**grid grid."""
    # exp(pi*H) < 2**(5*ceil(H)). The containment check below also
    # covers all rounding errors in the Horner loop and center factor.
    extra = 1+isqrt(int(kernel.radius2.floor()))
    with ctx.workprec(grid+64+5*extra):
        degree, error = cutoff(kernel, grid)
        scale = 1 << grid
        value, pi = acb(0), arb.pi()
        for j, x, y, den in moment_rows(kernel.real, kernel.imag, degree):
            value = value*pi+acb(x, y)/arb(den)
            if j == degree:
                den_bits = int(den.bit_length())
        value *= (-pi*kernel.center).exp()
        value *= scale

        def rounded(t):
            n = midpoint_numerator(t, 0)
            if not abs(t-n)+error*scale < 1:
                raise ArithmeticError("failed to certify the cell on the output grid")
            return n
        return rounded(value.real), rounded(value.imag), degree, den_bits


def schedule(b):
    """Use a stronger target than 20*b for each discarded tail."""
    delta = slab_width(Precision(b, 2))
    cut = isqrt((2*(20*b+96))//3)+1
    margin = isqrt((20*b+96)//2)+1
    small = (20*b+96)//4+1
    return dict(cut=cut, radius=cut+delta+margin, small=small)


def evaluate(length, alpha, beta, b, jobs=1, *, force=False, cells=None):
    """Use an audit-only table to reuse equal and conjugate integrals."""
    if jobs < 1 or b < 1 or length < 1:
        raise ValueError("expected a positive length, precision and worker count")
    grid = 20*b + ceil_log2(length) + 32
    stats, bounds = Counter(), {}
    with ctx.workprec(grid+96):
        weights = {}
        for term, _, factor, minimum in retained_terms(
                length, alpha, beta, b, stats, bounds, **schedule(b), force=force):
            kernel, angle, conjugate = center(term, minimum)
            pair = weights.setdefault(kernel, [acb(0), acb(0)])
            pair[conjugate] += term.sign*factor*acb(angle).exp_pi_i()
        if not weights or stats["integrated"]+stats["bounded_directly"] != stats["points"]:
            raise ArithmeticError("incomplete lattice traversal")
        stats["kernels"] = len(weights)
        stats["grid_bits"] = grid
        unit = Q(1, 1 << grid)
        error = arb(0, unit)

        def combine(rows):
            answer = acb(0)
            for (kernel, (pos, neg)), (x, y, degree, den_bits) in zip(
                    weights.items(), rows, strict=True):
                cell = acb(x*unit, y*unit) + acb(error, error)
                if cells is not None:
                    cells[kernel] = cell
                answer += pos*cell + neg*cell.conjugate()
                stats["moments"] += degree+1
                stats["max_degree"] = max(stats["max_degree"], degree)
                stats["max_den_bits"] = max(stats["max_den_bits"], den_bits)
            return answer

        run = partial(modular_cell, grid=grid)
        if jobs == 1:
            answer = combine(map(run, weights))
        else:
            with ProcessPoolExecutor(max_workers=jobs) as pool:
                answer = combine(pool.map(run, weights))
        tail = arb(0, sum(bounds.values()).upper())
        return answer + acb(tail, tail), stats, bounds


def example(large):
    if large:
        length = 2**31-1
        return length, Q(1, length-1), Q(3, length-1), 62
    return 257, Q(1, 3), Q(1, 5), 14


def compare_cells(length, alpha, beta, b, cells, expected):
    """Check individual signs and phases before terms have a chance to cancel."""
    from audit_mixed import one_integral

    counts = Counter()
    with ctx.workprec(192):
        largest = arb(0)
        for term, x, _, minimum in retained_terms(
                length, alpha, beta, b, counts, {}, **schedule(b)):
            kernel, angle, conjugate = center(term, minimum)
            cell = cells[kernel]
            value = cell.conjugate() if conjugate else cell
            value *= term.sign*acb(angle).exp_pi_i()
            ref = one_integral(term, x)
            distance = abs(value-ref)
            if not value.overlaps(ref) or not distance < Q(1, 1 << 90):
                raise ArithmeticError(("individual cell mismatch", x, term, distance))
            largest = max(largest, distance.upper())
        if counts["integrated"] != expected:
            raise ArithmeticError("the independent cell traversal differs")
        print("checked unweighted cells", expected,
              "maximum discrepancy bound", largest.str(12))


def audit(large, jobs=1, *, compare=False):
    length, alpha, beta, b = example(large)
    cells = {} if compare else None
    enclosure, stats, bounds = evaluate(length, alpha, beta, b, jobs, cells=cells)
    with ctx.workprec(20*b+256):
        if large:
            # One complete period cancels, leaving the initial phase.
            reference = acb(2*beta).exp_pi_i()
        else:
            reference = sum(acb(2*(alpha*x+beta)).exp_pi_i() for x in range(length))
        difference = abs(enclosure-reference)
        if not enclosure.contains(reference) or not difference < Q(1, 1 << (20*b)):
            raise ArithmeticError(("failed mixed-box comparison", enclosure, reference))
        print("length", length, "b", b, "alpha", alpha, "beta", beta)
        print("schedule", schedule(b))
        print("counts", dict(sorted(stats.items())))
        print("omitted masses", {k: v.str(8) for k, v in bounds.items()})
        print("enclosure", enclosure.str(32))
        print("absolute discrepancy bound", difference.upper().str(12))
        print("verified absolute discrepancy < 2^(-%d)" % (20*b))
    if compare:
        compare_cells(length, alpha, beta, b, cells, stats["integrated"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--compare-cells", action="store_true",
                        help="also check each integrated cell against Acb quadrature")
    args = parser.parse_args()
    audit(args.large, args.jobs, compare=args.compare_cells)
