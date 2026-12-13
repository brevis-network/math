"""Reference computation for the continuous-window DLP bound.

Use python3 accelerated.py 7 2 4 --trace on small prime fields. The
theoretical window and precision constants make the long-axis branch
extremely expensive. It is specified for reproducibility, not recommended
for large inputs. audit_continuous.py provides a reduced-parameter check.
"""

import argparse
from dataclasses import dataclass
from itertools import product
from math import isqrt, prod

from flint import fmpq as Q

from dlog import PrimeLog, ceil_log2, fixed_box
from dyadic import inverse_sqrt, pi_fixed, round_ratio, rounded_shift, unit_fixed
from theta_lattice import dot, fractional, geometry, minus_multiple, sphere


def accelerated_digits(n):
    """Ceiling of sqrt(8*n/(3*ceil(log2 n))), with the p=2 convention."""
    return min(n, 1+isqrt((8*n-1)//(3*max(1, (n-1).bit_length()))))


@dataclass(frozen=True)
class Axis:
    width: Q
    reference: Q
    spans: tuple = ()
    direction: int = 0
    sign: int = 1

    @property
    def fine(self):
        return len(self.spans) == 2

    @property
    def budget(self):
        return sum(hi**2 for _, hi in self.spans)


def slabs(lam):
    """The endpoint of every retained interval has square <= 1024*lambda."""
    a, b = 0, 1
    while b*b <= 1024*lam:
        yield a, b
        a, b = b, 2*b


def continuous_axes(lo, hi, params):
    """The coarse interval and both signed corrections at each finer width."""
    length = hi-lo
    if length <= 0:
        raise ValueError("nonempty interval required")
    a, b = Q(2*lo-1, 2), Q(2*hi-1, 2)
    yield Axis(Q(length), a, ((0, 1),), 1)
    cutoff = 1 << ((params.width_bits+1)//2)
    depth = ceil_log2(2*cutoff*length)
    ranges = tuple(slabs(params.lam))
    for j in range(1, depth+1):
        s = Q(length, 1 << j)
        for ref, sign in ((a, 1), (b, -1)):
            for direction in (1, -1):
                for t, v in product(ranges, repeat=2):
                    if t[1]**2 + v[1]**2 <= 1024*params.lam:
                        yield Axis(s, ref, (t, v), direction, sign*direction)


def axis_choices(interval, params):
    lo, hi = interval
    if hi <= lo:
        raise ValueError("nonempty interval required")
    if hi-lo <= params.first:
        width = Q(1, 1 << params.width_bits)
        for j in range(lo, hi):
            yield Axis(width, Q(j))
    else:
        yield from continuous_axes(lo, hi, params)


def groups(box, params):
    # product stores the individual axes only.
    for axes in product(*(axis_choices(i, params) for i in box)):
        if sum(a.budget for a in axes) <= 1024*params.lam:
            yield axes


def zeroes(rows, cols):
    return [[Q(0)]*cols for _ in range(rows)]


def homogeneous_interval(interval, position, m):
    """Coefficients of lo + (hi-lo)*x, in variables (1,x1,...,xm)."""
    lo, hi = interval
    result = [Q(0)]*(m+1)
    result[0], result[position] = Q(lo), Q(hi-lo)
    return result


def shifts(axes):
    """Columns for the displacements -alpha, -beta, and t+v penalties."""
    d = len(axes)//2
    m = sum(len(axis.spans) for axis in axes)
    dc, df, penalty = zeroes(m+1, 2*d), zeroes(m+1, 2*d), zeroes(m+1, m+1)
    next_position = 1
    for i, axis in enumerate(axes):
        if not axis.spans:
            continue
        t = homogeneous_interval(axis.spans[0], next_position, m)
        block = dc if i < d else df
        for j, u in enumerate(t):
            block[j][i] = -axis.direction*u
        next_position += 1
        if axis.fine:
            v = homogeneous_interval(axis.spans[1], next_position, m)
            next_position += 1
            values = [x+y for x, y in zip(t, v)]
            for j, x in enumerate(values):
                if x:
                    for k, y in enumerate(values):
                        if y:
                            penalty[j][k] += x*y/3
    return tuple(map(tuple, dc)), tuple(map(tuple, df)), tuple(map(tuple, penalty))


@dataclass(frozen=True)
class Leaf:
    """sign / sqrt(den) * exp(2*pi*i*phase) * integral exp(pi*q)."""
    sign: int
    den: Q
    phase: Q
    real: tuple
    imag: tuple


def kernel_polynomial(data, prepared, reference, xi, dual):
    """Homogeneous real and imaginary forms for one transformed point.

    Both the representative t and the frequency f are affine in the
    integration variables. Use the phase <f,Qt>+<dual,t> directly and
    subtract its exact value at the reference point.
    """
    dc, df, penalty = prepared
    m = len(dc)
    t = list(dc)
    f = list(df)
    t[0] = minus_multiple(reference, -1, dc[0])
    f[0] = minus_multiple(xi, -1, df[0])
    x = [minus_multiple(v, 1, data.project(v)) for v in t]
    y = [tuple(-q for q in data.project(v)) for v in f]
    y[0] = minus_multiple(y[0], -1, dual)
    qref = minus_multiple(reference, 1, data.project(reference))
    base = dot(xi, qref) + dot(dual, reference)
    re, im = zeroes(m, m), zeroes(m, m)
    for i in range(m):
        for j in range(i+1):
            real = -dot(x[i], x[j]) - dot(y[i], y[j]) - penalty[i][j]
            imag = dot(f[i], x[j]) + dot(f[j], x[i])
            if not i:
                imag += dot(dual, t[j])
            if not j:
                imag += dot(dual, t[i])
            re[i][j] = re[j][i] = real
            im[i][j] = im[j][i] = imag
    im[0][0] -= 2*base
    return fractional(base), tuple(map(tuple, re)), tuple(map(tuple, im))


def leaves(matrix, linear, axes, radius2, stats=None):
    """One fixed rational lattice and one sphere traversal for the group."""
    d = len(matrix)
    if len(linear) != d or len(axes) != 2*d:
        raise ValueError("inconsistent dimension")
    prepared = shifts(axes)
    widths = tuple(axis.width for axis in axes)
    data = geometry(matrix, widths)
    reference = tuple(-a.reference/a.width for a in axes[:d])
    reference += tuple(-a.width*z for a, z in zip(axes[d:], linear))
    xi = (Q(0),)*d + tuple(-a.reference/a.width for a in axes[d:])
    px = data.project(reference)
    shift = minus_multiple(minus_multiple(reference, 1, px), 1, data.project(xi))
    volume = prod(hi-lo for a in axes for lo, hi in a.spans)
    factor = prod(widths[d:])*volume
    den = prod(data.prefix_sq, start=Q(1))*3**sum(a.fine for a in axes)/factor**2
    sign = prod(a.sign for a in axes)
    cut = len(data.suffix)
    if stats is not None:
        stats["groups"] += 1
        stats[f"split={data.k}"] += 1
    for z, norm2 in sphere(data.gso, shift, radius2):
        t, w = reference, (Q(0),)*(2*d)
        for j, v in enumerate(data.suffix):
            t = minus_multiple(t, -z[j], v)
        for j, v in enumerate(data.dual, cut):
            w = minus_multiple(w, -z[j], v)
        phase, re, im = kernel_polynomial(data, prepared, t, xi, w)
        if stats is not None:
            stats["points"] += 1
        # All spans start at zero in this special case.
        if all(lo == 0 for a in axes for lo, hi in a.spans):
            if re[0][0] != -norm2 or im[0][0]:
                raise ArithmeticError("reference-point polynomial mismatch")
        yield Leaf(sign, den, phase, re, im)


def polynomial_integral(leaf, degree, work):
    """Integrate a rational Taylor polynomial by modular path summation."""
    from modular_faces import integrate_polynomial

    pi = Q(pi_fixed(work), 1 << work)
    matrices = (tuple(tuple(pi*t for t in row) for row in form)
                for form in (leaf.real, leaf.imag))
    return integrate_polynomial(*matrices, degree)


def contribution(leaf, degree, work, output):
    """Compute the two integer numerators at a fixed output precision.

    On the full schedule, |1/sqrt(den)| <= 2**(10*lambda). The final
    componentwise rounding of the complex prefactor is at 256*lambda bits.
    """
    if output > work:
        raise ValueError("insufficient work precision")
    a, b = polynomial_integral(leaf, degree, work)
    root_bits = work+6
    angle_bits = work + (work+15)//16 + 6
    root = leaf.sign*inverse_sqrt(leaf.den, root_bits)
    re, im = unit_fixed(leaf.phase, angle_bits)
    shift = root_bits+angle_bits-work
    cr, ci = rounded_shift(re*root, shift), rounded_shift(im*root, shift)

    def rounded(z):
        return round_ratio(int(z.p), int(z.q) << (work-output))
    return rounded(cr*a-ci*b), rounded(cr*b+ci*a)


def proof_degree(leaf, lam):
    """Take N+1 >= 24*max |q| and >= 256*lambda, using a rational bound.

    The homogeneous vector has entries of absolute value at most one. The
    norm of the entire polynomial is also bounded by 16384*lambda from
    the truncation of the group and the reference ball.
    """
    height = sum((abs(v) for matrix in (leaf.real, leaf.imag)
                  for row in matrix for v in row), Q(0))
    bound = min(height, Q(16384*lam))
    return max(int((24*bound).ceil()), 256*lam)-1


def continuous_box(matrix, linear, box, params, stats):
    """Use the same implicit binary denominator as dlog.fixed_box."""
    if all(hi-lo <= params.first for lo, hi in box):
        stats["short_boxes"] += 1
        return fixed_box(matrix, linear, box, params, stats)

    lam = params.lam
    stats["continuous_boxes"] += 1
    total_real = total_imag = 0
    for axes in groups(box, params):
        for leaf in leaves(matrix, linear, axes, 4096*lam, stats):
            degree = proof_degree(leaf, lam)
            a, b = contribution(leaf, degree, 256*lam, 128*lam)
            total_real += a
            total_imag += b
    # One last conversion to the denominator used by the shared weighted DFT.
    return rounded_shift(total_real, 18*lam), rounded_shift(total_imag, 18*lam)


class ContinuousPrimeLog(PrimeLog):
    digit_count = staticmethod(accelerated_digits)
    evaluate_box = staticmethod(continuous_box)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    instance = ContinuousPrimeLog(args.p, args.g, args.h)
    answer = instance.solve()
    if args.trace:
        print(f"d={instance.d}, B={instance.base}")
        for u, residue, count in instance.trace:
            print(f"U={u}: Z mod p={residue}, C={count}")
        print(dict(sorted(instance.stats.items())))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
