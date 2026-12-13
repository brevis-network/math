"""Certified finite experiments with the continuous-window acceleration.

The main test evaluates actual bilinear sums. Each group uses one rational
lattice enumeration and integrates the quadratic exponent at each leaf by
the face recurrences for unit cubes. This independent test uses Acb
intervals, smaller boxes and adaptive Taylor degrees. It stores the small
face table. The polynomial-space exact modular calculation is tested
separately in verify_faces.py.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import prod

from flint import acb, arb, ctx, fmpq as Q, fmpq_mat

from theta_lattice import dot, gauss, geometry, minus_multiple, sphere, unit
from verify_dlog import Verifier


# Hermitian conjugation is never used. All matrices represent bilinear
# products over Q[i], as two ordinary rational matrices.
ZERO, ONE, HALF = Q(0), Q(1), Q(1, 2)
CUTOFF = 3
RADIUS = 6
LOCAL_BITS = 64


def at(value):
    return acb(*value)


def solve_system(matrix, rhs):
    """One rational solution to a rectangular system over Q[i], or None."""
    cols = len(matrix[0])
    rows = []
    for row, (a, b) in zip(matrix, rhs, strict=True):
        x, y = zip(*row)
        rows.append([*x, *(-t for t in y), a])
        rows.append([*y, *x, b])
    rref, rank = fmpq_mat(rows).rref()
    result = [ZERO] * (2*cols)
    for i in range(rank):
        pivot = next(j for j in range(2*cols+1) if rref[i, j])
        if pivot == 2*cols:
            return None
        result[pivot] = rref[i, 2*cols]
    return tuple(zip(result[:cols], result[cols:]))


@lru_cache(maxsize=16384)
def face_direction(a, half_linear):
    """Return z with A z=b/2 or v with A v=0, b.T v=1."""
    z = solve_system(a, half_linear)
    if z is not None:
        return True, z
    v = solve_system(a + (half_linear,), ((ZERO, ZERO),)*len(a) + ((HALF, ZERO),))
    if v is None:
        raise ArithmeticError("singular-face direction missing")
    return False, v


def sum_entries(m, indices):
    return sum((m[i][j] for i in indices for j in indices), ZERO)


def shift_at_center(matrix):
    """Enclose q([0,1]^s) by the hull of its degree-two Bernstein data.

    The product Bernstein coefficient indexed by k has x_i -> k_i/2,
    x_i**2 -> 1_{k_i=2}. A homogeneous coordinate indexed by 0 is one.
    """
    dim = len(matrix) - 1
    values = []
    for k in product((0, 1, 2), repeat=dim):
        v = (2,) + k
        numerator = sum(
            v[i] * v[j] * matrix[i][j] for i in range(dim+1) for j in range(dim+1)
        ) - sum((matrix[i][i] for i in range(1, dim+1) if v[i] == 1), ZERO)
        values.append(numerator / 4)
    return min(values), max(values)


def degree_for(radius2):
    """Choose N with (pi*radius)^(N+1)/(N+1)! below the local budget."""
    radius = arb.pi() * arb(radius2).sqrt()
    budget = Q(1, 1 << LOCAL_BITS)
    tail, degree = radius, 0
    while not (tail < budget):
        degree += 1
        tail *= radius / (degree+1)
        if degree > 4000:
            raise ArithmeticError("example outside the intended degree range")
    return degree, tail.upper()


def integral_moments(real, imag, shift, degree):
    """Integrate the degree-N exponential polynomial on each face.

    The polynomial is pi*(q-shift). Store one row of moments per face.
    Each child supplies one extra entry for the singular branch.
    """
    s = len(real) - 1
    pi = arb.pi()
    faces = {}
    stats = Counter()
    for dim in range(s+1):
        size = degree + s - dim + 1
        for face in product((-1, 0, 1), repeat=s):
            if face.count(-1) != dim:
                continue
            free = [j+1 for j, v in enumerate(face) if v == -1]
            fixed = [0] + [j+1 for j, v in enumerate(face) if v == 1]
            c = acb(sum_entries(real, fixed) - shift[0],
                    sum_entries(imag, fixed) - shift[1])
            if dim == 0:
                values = [acb(1)]
                factor = pi*c
                for j in range(1, size):
                    values.append(values[-1]*factor/j)
                faces[face] = values
                continue
            a = tuple(tuple((real[i][j], imag[i][j]) for j in free) for i in free)
            half_b = tuple((sum((real[i][j] for j in fixed), ZERO),
                            sum((imag[i][j] for j in fixed), ZERO)) for i in free)
            in_image, vector = face_direction(a, half_b)
            offset = 0 if in_image else 1
            acc = [acb(0)] * size
            for i, index in enumerate(free):
                for side in (0, 1):
                    coeff = (2*side - 1) * at(vector[i])
                    coeff = (coeff + side) if in_image else coeff / pi
                    if coeff.is_zero():
                        continue
                    child = face[:index-1] + (side,) + face[index:]
                    row = faces[child]
                    for j in range(size):
                        acc[j] += coeff * row[j+offset]
            if in_image:
                stats["image"] += 1
                factor = 2*pi*(c - sum((at(v)*at(w) for v, w in zip(vector, half_b)), acb(0)))
                last = acb(0)
                for j in range(size):
                    last = (acc[j] + factor*last) / (dim + 2*j)
                    acc[j] = last
            else:
                stats["singular"] += 1
            if not acc[0].contains(1):
                raise ArithmeticError("constant moment failed")
            faces[face] = acc
    return sum(faces[(-1,)*s], acb(0)), stats


def integrate(real, imag):
    """Certified integral when Re q <= 0 on the entire cube.

    Factor out the exponential at a fixed complex shift. Taylor's integral
    remainder is bounded after factoring it back in since both the shift
    and q have nonpositive real parts.
    """
    lo, hi = shift_at_center(real)
    bottom, top = shift_at_center(imag)
    mid = min(ZERO, (lo+hi)/2)
    center = (mid, (bottom+top)/2)
    radius2 = max((lo-mid)**2, (hi-mid)**2) + ((top-bottom)/2)**2
    degree, tail = degree_for(radius2)
    value, stats = integral_moments(real, imag, center, degree)
    stats["degree_sum"] = degree
    stats["integrals"] = 1
    stats[f"cube_{len(real)-1}"] = 1
    result = value * (arb.pi()*at(center)).exp()
    error = arb(0, tail)
    result += acb(error, error)
    return result, stats


@dataclass(frozen=True)
class Axis:
    width: Q
    center: Q
    slope: int
    sign: int
    fine: bool


def axes(length):
    """Use an exact finite [0,3]^2 cut for each endpoint correction."""
    left, right = -HALF, length - HALF
    yield Axis(Q(length), left + Q(length, 2), 1, 1, False)
    s = Q(length)
    while s > Q(1, 4):
        s /= 2
        for endpoint, end_sign in ((left, 1), (right, -1)):
            for sign in (1, -1):
                yield Axis(s, endpoint + sign*s*Q(CUTOFF, 2),
                           sign*CUTOFF, sign*end_sign, True)


def axis_error(length):
    """Over the integer line, include both the finest layer and cut tails."""
    pi = arb.pi()
    s = Q(length)
    loss = arb(0)
    # For t >= T, (t+v)^2 >= T^2 + 2*T*(t-T+v). Either variable can be large.
    tail = 2 * gauss(Q(CUTOFF**2, 3)) / (arb(3).sqrt() * (2*pi*CUTOFF/3)**2)
    while s > Q(1, 4):
        s /= 2
        loss += 4 * (1 + s) * tail
    loss += 2 * gauss(1/(4*s*s)) / (1-gauss(2/(s*s)))
    return loss.upper()

@dataclass(frozen=True)
class Piece:
    """One fine or coarse variable in the local quadratic polynomial."""
    slope: int
    fine: bool
    length2: Q
    linear: Q
    quadratic: Q
    imag: Q

    def minimum(self):
        # The omitted v variable can only increase the energy. At v=0
        # minimize the resulting convex univariate quadratic in z.
        c, l, a = self.length2, self.linear, self.quadratic
        if self.fine:
            c += Q(CUTOFF**2, 12)
            l -= Q(self.slope, 6)
            a += Q(1, 3)
        half = Q(abs(self.slope), 2)
        if a:
            z = max(-half, min(half, l/a))
        else:
            z = half if l > 0 else -half
        return c - 2*l*z + a*z*z


def polynomial(pieces, cross):
    """Build the two symmetric homogeneous matrices of q, without pi.

    Each displacement is z=slope*(u-1/2). The fine weight contributes
    -(T*(u+v))^2/3. The sole cross term is 2i*cross*z_x*z_y.
    """
    dim = 1 + sum(1 + p.fine for p in pieces)
    a = [[ZERO]*dim for _ in range(dim)]
    b = [[ZERO]*dim for _ in range(dim)]
    displacements = []
    i = 1
    for p in pieces:
        direction = {0: -Q(p.slope, 2), i: Q(p.slope)}
        displacements.append(direction)
        a[0][0] -= p.length2
        for j, v in direction.items():
            a[0][j] += p.linear*v
            a[j][0] += p.linear*v
            b[0][j] += p.imag*v
            b[j][0] += p.imag*v
            for k, w in direction.items():
                a[j][k] -= p.quadratic*v*w
        if p.fine:
            for j, k in product((i, i+1), repeat=2):
                a[j][k] -= Q(CUTOFF**2, 3)
        i += 1 + p.fine
    if cross:
        x, y = displacements
        for j, v in x.items():
            for k, w in y.items():
                b[j][k] += cross*v*w
                b[k][j] += cross*v*w
    return tuple(map(tuple, a)), tuple(map(tuple, b))


def term_data(data, ax, ay, linear):
    """Reference-center split, including both mixed phase contributions."""
    c = (-ax.center/ax.width, -ay.width*linear)
    xi = (ZERO, -ay.center/ay.width)
    qc = minus_multiple(c, 1, data.project(c))
    py = data.project(xi)
    offset = minus_multiple(qc, 1, py)
    ex, ey = (ONE, ZERO), (ZERO, ONE)
    qxx, qyx = minus_multiple(ex, 1, data.project(ex))
    pyy = data.project(ey)[1]
    m = len(data.suffix)
    for z, norm in sphere(data.gso, offset, RADIUS**2):
        x0, t0 = qc, c
        for j in range(m):
            x0 = minus_multiple(x0, -z[j], data.projected[j])
            t0 = minus_multiple(t0, -z[j], data.suffix[j])
        w = (ZERO, ZERO)
        for j, v in enumerate(data.dual, m):
            w = minus_multiple(w, -z[j], v)
        y0 = minus_multiple(w, 1, py)
        angle = dot(xi, x0) + dot(w, t0)
        if dot(x0, x0) + dot(y0, y0) != norm:
            raise ArithmeticError("split energy mismatch")
        px = Piece(ax.slope, ax.fine, x0[0]**2+y0[0]**2, x0[0], qxx, -y0[0])
        py_axis = Piece(ay.slope, ay.fine, x0[1]**2+y0[1]**2, -y0[1], pyy, -x0[1])
        yield (px, py_axis), qyx, angle


def quadratic_integral(pieces, cross):
    # Exact rational linear solves can give very large coefficients on
    # nearly singular faces. Retry just that integral when cancellation
    # makes its enclosure too wide. No expected answer enters this test.
    matrices = polynomial(pieces, cross)
    bits = ctx.prec
    for retries in range(6):
        with ctx.workprec(bits):
            value, stats = integrate(*matrices)
            if value.is_finite() and value.rad() < Q(1, 1 << (LOCAL_BITS - 3)):
                stats["precision_retries"] = retries
                stats[f"bits_{bits}"] = 1
                return value, stats
        bits *= 2
    raise ArithmeticError("could not enclose the face recurrence")


class ContinuousCheck:
    def __init__(self):
        self.cache = {}
        self.stats = Counter()
        self.bits = ctx.prec

    def one(self, pieces, cross):
        if self.bits != ctx.prec:
            raise ArithmeticError("changed precision while reusing cached intervals")
        if not cross and len(pieces) == 2:
            # In two dimensions a zero cross coefficient makes both
            # orthogonal projectors diagonal with entries in {0,1}.
            # Each separate real exponent is then nonpositive.
            if any(piece.minimum() < 0 for piece in pieces):
                raise ArithmeticError("invalid real exponent in a separated integral")
            return self.one((pieces[0],), ZERO) * self.one((pieces[1],), ZERO)
        key = pieces, cross
        if key not in self.cache:
            value, stats = quadratic_integral(pieces, cross)
            self.stats.update(stats)
            self.cache[key] = value
        return self.cache[key]

    def group(self, ax, ay, phase, linear):
        data = geometry(((phase,),), (ax.width, ay.width))
        self.stats[f"k={data.k}"] += 1
        prefactor = arb(ay.width) / arb(prod(data.prefix_sq, start=ONE)).sqrt()
        weight = ax.sign * ay.sign * (CUTOFF**2 / arb(3).sqrt())**(ax.fine+ay.fine)
        # The actual center is displaced by at most half the slab length.
        margin = RADIUS - arb(Q(ax.slope**2 + ay.slope**2, 4)).sqrt()
        if not margin > 0:
            raise ArithmeticError("bad reference-ball radius")
        tail = (-arb.pi()*margin**2/2).exp() * prod(
            1 + arb(2/h).sqrt() for h in data.gso[1])
        total, tiny = acb(0), arb(0)
        for pieces, cross, angle in term_data(data, ax, ay, linear):
            self.stats["points"] += 1
            if cross:
                self.stats["coupled"] += 1
            minimum = sum((p.minimum() for p in pieces), ZERO)
            if minimum < 0:
                raise ArithmeticError("negative Gaussian energy")
            if minimum >= 9:
                self.stats["bounded_directly"] += 1
                tiny += gauss(minimum)
            else:
                total += unit(angle) * self.one(pieces, cross)
        spill = arb(0, (tail + tiny).upper())
        return prefactor * weight * (total + acb(spill, spill))

    def box(self, x, y, phase, linear):
        dx, dy = axis_error(x), axis_error(y)
        loss = dx*y + dy*x + dx*dy
        if not loss < Q(1, 4):
            raise ArithmeticError("coarse truncation not suitable for this box")
        value = sum((self.group(ax, ay, phase, linear)
                     for ax, ay in product(axes(x), axes(y))), acb(0))
        spill = arb(0, loss.upper())
        return value + acb(spill, spill)


def control(x, y, phase, linear):
    """Independent direct reference for the tiny experiments only."""
    return sum((acb(2*(phase*i+linear)*j).exp_pi_i()
                for i in range(x) for j in range(y)), acb(0))


class IntegralVerifier(Verifier):
    """Use the continuous formula in all nonconstant frequencies for d=1."""

    def __init__(self, p, g, h, *, trace=False):
        super().__init__(p, g, h, digits=1)
        self.engine = ContinuousCheck()
        self.frequencies = {}
        self.trace = trace
        self.discrepancy = arb(0)

    def frequency(self, matrix, linear, box):
        (x0, x), (y0, y) = box
        if x0 or y0:
            raise AssertionError("expected a pair of prefixes")
        phase, shift = matrix[0][0], linear[0]
        key = (x, y, phase, shift)
        if key not in self.frequencies:
            value = self.engine.box(*key)
            # This brute-force sum is solely an independent check. Only
            # the lattice and face result goes to the DFT and CRT.
            check = control(*key)
            if not value.contains(check):
                raise ArithmeticError(f"unverified integral at {key}")
            error = abs(value-check).upper()
            if not error < Q(1, 4):
                raise ArithmeticError(f"integral too wide at {key}")
            self.discrepancy = self.discrepancy.max(error)
            self.frequencies[key] = value
            if self.trace:
                print(f"U={x}  phase={phase}  shift={shift}  {value.str(7)}", flush=True)
        self.stats["frequency_calls"] += 1
        return self.frequencies[key]


def example(p, g, h, *, trace=False, all_prefixes=False):
    verifier = IntegralVerifier(p, g, h, trace=trace)
    answer = verifier.solve()
    if all_prefixes and p > 2:
        for u in range(1, p):
            verifier.prefix(u)
    # Audit the final result, all prefix counts and all lifted integers.
    from audit_small import direct_lift
    solutions = [i for i in range(p-1) if pow(g, i, p) == h]
    if answer != (solutions[0] if solutions else None):
        raise AssertionError("incorrect least exponent")
    for u, result in verifier.runs.items():
        expected = sum(direct_lift(p, g, h, verifier.base, 1, u))
        if result.lifted != expected or result.count != sum(i < u for i in solutions):
            raise AssertionError(f"incorrect prefix {u}")
    return answer, verifier


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--bits", type=int, default=640)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--all-prefixes", action="store_true")
    args = parser.parse_args()
    if args.bits < 64:
        parser.error("use at least 64 bits")
    ctx.prec = args.bits
    answer, v = example(args.p, args.g, args.h, trace=args.trace, all_prefixes=args.all_prefixes)
    for u, result in v.runs.items():
        print(f"U={u}, C={result.count}, Z={result.lifted}, residues={result.residues}")
    print("DFT checks:", dict(sorted(v.stats.items())))
    print("distinct frequency sums:", len(v.frequencies))
    print("continuous checks:", dict(sorted(v.engine.stats.items())))
    print("maximum distance to reference:", v.discrepancy.str(9))
    print("maximum certified weighted error:", v.max_weighted_error.str(9))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
