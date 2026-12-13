"""Rational multiscale windows and certified finite experiments for integer boxes.

The proof uses conservative uniform bounds. For reproducible small examples
this module bounds the realized l1 error over Z using Arb intervals.
The 'grid' option uses dyadic refinement. 'hybrid' uses the same
grid except for singleton intervals, which admit a single narrow Gaussian.
'quadrature' is an independent multiscale control. 'pairs' is for tiny inputs.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import prod

from flint import acb, arb, ctx, fmpq as Q, fmpq_poly

from theta_lattice import gauss, gaussian_sum


@dataclass(frozen=True)
class Parameters:
    mode: str = "grid"
    radius2: int = 24
    mesh: int = 4
    support: int = 16
    mask_bits: int = 64
    order: int = 5
    panels: int = 1
    fine_bits: int = 2
    delta_bits: int = 12

    def __post_init__(self):
        if self.mode not in ("grid", "hybrid", "quadrature", "pairs"):
            raise ValueError("unknown window mode")
        if min(self.order - 1, self.panels, self.fine_bits,
               self.delta_bits, self.radius2, self.support, self.mask_bits) < 1:
            raise ValueError("invalid quadrature or truncation parameters")
        if self.mesh < 2 or self.mesh & (self.mesh - 1):
            raise ValueError("--mesh must be a power of two, at least two")

    @classmethod
    def theoretical(cls, n, dimension, r, level=None):
        """The note's full precision, or W_j for a retained sparse-grid level."""
        b = n + (r - 1).bit_length()
        m = 64 * b if level is None else (64 * b.bit_length()) << level
        if m > 64 * b:
            raise ValueError("the exact final level is always discarded")
        lam = b + dimension * (128 * (b + 1) - 1).bit_length()
        a = 1 << (((4*m - 1).bit_length() + 1) // 2)
        return cls("grid", 64 * lam, a, a*a, 4*m + 2)


@dataclass(frozen=True)
class Gaussian:
    center: Q
    width: Q
    weight: arb


@lru_cache(maxsize=32)
def refinement(mesh, support, bits):
    """Return the exact dyadic mask b_u on -support,...,support.

    The infinite mask is 2/(sqrt(3) A) exp(-pi u^2/(3 A^2)).
    Correct b_0 and b_1 so each parity class sums to exactly 1.
    """
    with ctx.workprec(max(ctx.prec, bits + 64)):
        scale = 1 << bits
        values = []
        for u in range(support + 1):
            c = 2 * gauss(Q(u*u, 3 * mesh**2)) / (mesh * arb(3).sqrt())
            a = int((c.mid().fmpq() * scale + Q(1, 2)).floor())
            d = Q(a, scale)
            if not abs(c - d) < Q(2, scale):
                raise ArithmeticError("mask coefficient could not be certified")
            values.append(d)
    return normalize_mask(values)


def normalize_mask(values):
    """Reflect the coefficients at zero and make both parity sums exact."""
    support = len(values) - 1
    mask = values[1:][::-1] + values
    for parity in (0, 1):
        first = (support + parity) % 2
        mask[support + parity] += 1 - sum(mask[first::2])
        if sum(mask[first::2]) != 1:
            raise ArithmeticError("inexact parity normalization")
    return tuple(mask)


def boundary_weights(length, mask):
    """Yield the nonzero coefficients of A(E_fine - refined E_coarse).

    'length' is N at the fine level. The two endpoint bands may overlap.
    The prefix sums keep the work independent of N away from its bit size.
    """
    support = len(mask) // 2
    partial = [[Q(0)], [Q(0)]]
    for u, coefficient in enumerate(mask, -support):
        for r in (0, 1):
            partial[r].append(partial[r][-1] + (coefficient if u % 2 == r else 0))
    bands = (range(-support, support),
             range(max(support, length - support), length + support))
    for band in bands:
        for k in band:
            table = partial[k % 2]
            lower = max(-support, k - length + 1) + support
            upper = min(support, k) + support + 1
            coefficient = int(0 <= k < length) - (table[upper] - table[lower])
            if coefficient:
                yield k, coefficient


def rational_grid(lo, hi, mesh, mask):
    """Yield (center, width, weight) using only rational arithmetic."""
    a = lo - Q(1, 2)
    length = hi - lo
    for k in range(mesh):
        yield a + Q(k * length, mesh), Q(length), Q(1, mesh)
    levels = (2 * mesh * length - 1).bit_length()
    for level in range(1, levels + 1):
        s = Q(length, 1 << level)
        for k, coefficient in boundary_weights(mesh << level, mask):
            yield a + k * s / mesh, s, coefficient / mesh


def grid_window(lo, hi, parameters):
    """Dyadic refinement without constructing the long fine grid."""
    mask = refinement(parameters.mesh, parameters.support, parameters.mask_bits)
    for center, width, weight in rational_grid(lo, hi, parameters.mesh, mask):
        yield Gaussian(center, width, arb(weight))


def grid_bound(length, parameters):
    """Count-independent analytic upper bound valid also for long intervals."""
    a, k = parameters.mesh, parameters.support
    levels = (2 * a * length - 1).bit_length()
    mask = refinement(a, k, parameters.mask_bits)
    pi = arb.pi()
    factor = 2 / (a * arb(3).sqrt())
    discrepancy = sum(
        abs(coefficient - factor * gauss(Q(u*u, 3*a*a)))
        for u, coefficient in enumerate(mask, -k)
    )
    discrepancy += factor * 3*a*a / (pi*k) * gauss(Q(k*k, 3*a*a))
    period_error = 4 * gauss(Q(3*a*a, 4))
    error = (7 + 12*a) * length * gauss(Q(a*a))
    for level in range(1, levels + 1):
        s = Q(length, 1 << level)
        error += (1 << (level - 1)) * (
            period_error * (1 + 2*s) + discrepancy * (1 + s)
        )
    return error.upper()


@lru_cache(maxsize=32)
def quadrature(order, panels):
    """Closed, equally spaced interpolatory quadrature over [0,1]."""
    nodes = tuple(Q(i, order - 1) for i in range(order))
    polynomial = fmpq_poly([1])
    for t in nodes:
        polynomial *= fmpq_poly([-t, 1])
    weights = defaultdict(lambda: Q(0))
    for x in nodes:
        quotient, remainder = divmod(polynomial, fmpq_poly([-x, 1]))
        if remainder:
            raise ArithmeticError("inexact interpolation division")
        w = quotient.integral()(1) / quotient(x)
        for panel in range(panels):
            weights[(panel + x) / panels] += w / panels
    return tuple(sorted((x, w) for x, w in weights.items() if w))


def multiscale(lo, hi, parameters):
    """Generate the coarse integral, then the two boundary corrections."""
    length = hi - lo
    a, c = lo - Q(1, 2), hi - Q(1, 2)
    s = Q(1 << (length - 1).bit_length())
    rule = quadrature(parameters.order, parameters.panels)
    for x, w in rule:
        yield Gaussian(a + length * x, s, arb(w * length / s))
    delta = Q(1, 1 << parameters.delta_bits)
    while s > Q(1, 1 << parameters.fine_bits):
        for x, w in rule:
            v = 1 + x
            weight = arb(w / (4 * v**2 * delta)) / arb.pi()
            for end, sign in ((a, 1), (c, -1)):
                yield Gaussian(end + s * delta, s / v, sign * weight)
                yield Gaussian(end - s * delta, s / v, -sign * weight)
        s /= 2


def short_window(lo, hi):
    # A half-integer center, width 1/2 and weight exp(pi) gives value 1
    # on the two adjacent integers. Handle the odd last point separately.
    for j in range(lo, hi - 1, 2):
        yield Gaussian(j + Q(1, 2), Q(1, 2), arb.pi().exp())
    if (hi - lo) % 2:
        yield Gaussian(Q(hi - 1), Q(1, 4), arb(1))


def l1_enclosure(lo, hi, window):
    """Upper-bound the full error, including both infinite tails."""
    pad = 2 + 5 * max(int(term.width.ceil()) for term in window)
    left = min(lo - pad, min(int(term.center.floor()) for term in window))
    right = max(hi + pad, 1 + max(int(term.center.ceil()) for term in window))
    error = arb(0)
    for x in range(left, right):
        value = sum(term.weight * gauss(((x - term.center) / term.width) ** 2)
                    for term in window)
        error += abs(value - int(lo <= x < hi))
    for term in window:
        for distance in (term.center - (left - 1), right - term.center):
            if distance <= 0:
                raise ArithmeticError("tail does not decrease")
            first = gauss((distance / term.width) ** 2)
            ratio = gauss((2 * distance + 1) / term.width**2)
            error += abs(term.weight) * first / (1 - ratio)
    return error.upper()


@lru_cache(maxsize=256)
def _window(lo, hi, parameters, bits):
    if hi <= lo:
        raise ValueError("interval must be nonempty")
    if parameters.mode == "hybrid" and hi - lo == 1:
        term = Gaussian(Q(lo), Q(1, 2 * parameters.mesh), arb(1))
        return (term,), l1_enclosure(lo, hi, (term,))
    if parameters.mode in ("grid", "hybrid"):
        terms = tuple(grid_window(lo, hi, parameters))
        bound = grid_bound(hi - lo, parameters)
        if hi - lo > 64 or len(terms) > 1000:
            return terms, bound
        return terms, bound.min(l1_enclosure(lo, hi, terms)).upper()
    if parameters.mode == "quadrature":
        terms = tuple(multiscale(lo, hi, parameters))
    else:
        terms = tuple(short_window(lo, hi))
    return terms, l1_enclosure(lo, hi, terms)


def window(interval, parameters):
    return _window(*interval, parameters, ctx.prec)


def box_sum(matrix, linear, intervals, parameters, stats=None):
    """Enclose the bilinear exponential sum on an integer box."""
    windows, errors = zip(*(window(interval, parameters) for interval in intervals))
    lengths = tuple(hi - lo for lo, hi in intervals)
    mass, loss = 1, arb(0)
    for length, err in zip(lengths, errors):
        loss = loss * (length + err) + mass * err
        mass *= length
    if not (loss < Q(1, 4)):
        raise ArithmeticError("window too coarse: refine the grid or quadrature")
    result = acb(0)
    for terms in product(*windows):
        widths = tuple(t.width for t in terms)
        centers = tuple(t.center for t in terms)
        weight = prod(t.weight for t in terms)
        result += weight * gaussian_sum(
            matrix, linear, widths, centers, parameters.radius2, stats
        )
    # An absolute complex error also bounds the error in each component.
    spill = arb(0, loss.upper())
    return result + acb(spill, spill)
