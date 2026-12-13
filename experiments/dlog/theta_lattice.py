"""Exact rational geometry and certified, truncated theta sums for the DLP note.

Vectors are rows in the implementation.  The *columns* of F in the note
are therefore passed as rows to the lattice routines.  All decisions about
projections, shortest vectors, and sphere boundaries are made over Q.
Only the final weights and roots of unity use Arb/Acb interval arithmetic.
"""

from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt, prod

from flint import acb, arb, ctx, fmpq as Q, fmpq_mat


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def minus_multiple(x, k, y):
    return tuple(a - k * b for a, b in zip(x, y, strict=True))


def fractional(x):
    return x - x.floor()


def nearest(x):
    return int((x + Q(1, 2)).floor())


def rows_of(matrix):
    return tuple(map(tuple, matrix.tolist()))


def orthogonalize(rows):
    """Gram-Schmidt: orthogonal rows, squared lengths, lower triangular mu."""
    orth, squares, mu = [], [], []
    for row in rows:
        coeff = tuple(dot(row, o) / h for o, h in zip(orth, squares))
        v = row
        for c, o in zip(coeff, orth):
            if c:
                v = minus_multiple(v, c, o)
        norm2 = dot(v, v)
        if not norm2:
            raise ValueError("lattice rows must be linearly independent")
        orth.append(v)
        squares.append(norm2)
        mu.append(coeff)
    return tuple(orth), tuple(squares), tuple(mu)


def sphere(gso, shift, bound):
    """Yield integer coordinates and squared norms of shifted points in a ball.

    The shift lies in the span of the supplied rows. At each node, the
    inequality is |b*z + a|^2 <= b^2 * remaining / h_i^2, with b positive.
    """
    orth, squares, mu = gso
    dim = len(orth)
    offset = tuple(dot(shift, o) / h for o, h in zip(orth, squares))
    coords = [0] * dim

    def visit(i, rem):
        if i < 0:
            yield tuple(coords), bound - rem
            return
        t = offset[i]
        for j in range(i + 1, dim):
            t += mu[j][i] * coords[j]
        a, b = int(t.p), int(t.q)
        width = isqrt(int((rem * b**2 / squares[i]).floor()))
        lo, hi = -((width + a) // b), (width - a) // b
        for z in range(lo, hi + 1):
            coords[i] = z
            yield from visit(i - 1, rem - squares[i] * (z + t) ** 2)

    yield from visit(dim - 1, Q(bound))


def _reduce_pair(a, b):
    """Exact Gauss reduction. The first row is a shortest vector."""
    while True:
        b = minus_multiple(b, nearest(dot(b, a) / dot(a, a)), a)
        if dot(b, b) >= dot(a, a):
            return a, b
        a, b = b, a


def _lll(rows):
    # Recomputing the small Gram-Schmidt tables keeps the verifier transparent.
    rows = list(rows)
    k = 1
    while k < len(rows):
        orth, sq, _ = orthogonalize(rows[:k])
        for j in reversed(range(k)):
            c = nearest(dot(rows[k], orth[j]) / sq[j])
            if c:
                rows[k] = minus_multiple(rows[k], c, rows[j])
        projected = rows[k]
        for o, h in zip(orth[:-1], sq[:-1]):
            projected = minus_multiple(projected, dot(projected, o) / h, o)
        if 4 * dot(projected, projected) >= 3 * sq[-1]:
            k += 1
        else:
            rows[k - 1], rows[k] = rows[k], rows[k - 1]
            k = max(1, k - 1)
    return tuple(rows)


def _extend_primitive(coeffs, rows):
    """Install a primitive combination as row 0 by integral 2x2 operations."""
    result = list(rows)
    a = coeffs[0]
    for j, b in enumerate(coeffs[1:], 1):
        if not b:
            continue
        g = gcd(a, b)
        # Choose s,t with a*s+b*t=g. The row operation has determinant 1.
        s = pow(a // g, -1, abs(b // g))
        t = (g - a * s) // b
        x, y = result[0], result[j]
        result[0] = tuple((a // g) * u + (b // g) * v for u, v in zip(x, y))
        result[j] = tuple(-t * u + s * v for u, v in zip(x, y))
        a = g
    if abs(a) != 1:
        raise ArithmeticError("the shortest vector must be primitive")
    if a < 0:
        result[0] = tuple(-v for v in result[0])
    return tuple(result)


def _hkz_tail(rows):
    """Reduce perpendicular to the first row, then lift and size-reduce."""
    first, tail = rows[0], rows[1:]
    norm = dot(first, first)
    projected = tuple(minus_multiple(v, dot(v, first) / norm, first) for v in tail)
    reduced = hkz(projected)
    if projected != reduced:
        p = fmpq_mat(projected)
        change = fmpq_mat(reduced) * p.transpose() * (p * p.transpose()).inv()
        if abs(change.det()) != 1 or any(x.q != 1 for x in change.entries()):
            raise ArithmeticError("non-unimodular projected transformation")
        tail = rows_of(change * fmpq_mat(tail))
    return (first,) + tuple(
        minus_multiple(v, nearest(dot(v, first) / norm), first) for v in tail
    )


@lru_cache(maxsize=2048)
def hkz(rows):
    """Small-dimensional, exact Kannan-style HKZ reduction for the verifier."""
    if len(rows) <= 1:
        return rows
    if len(rows) == 2:
        return _reduce_pair(*rows)
    rows = _lll(rows)
    while True:
        rows = _hkz_tail(rows)
        best = dot(rows[0], rows[0])
        if 4 * dot(rows[1], rows[1]) >= 3 * best:
            break
        rows = _reduce_pair(*rows[:2]) + rows[2:]
    shortest = None
    for coeffs, norm in sphere(orthogonalize(rows), (Q(0),) * len(rows[0]), best):
        if 0 < norm < best:
            best, shortest = norm, coeffs
    if shortest is None:
        return rows
    return _hkz_tail(_lll(_extend_primitive(shortest, rows)))


def _parallel(v, orth, squares):
    perpendicular = v
    for o, sq in zip(orth, squares):
        perpendicular = minus_multiple(perpendicular, dot(v, o) / sq, o)
    return minus_multiple(v, 1, perpendicular)


def reverse_dual(rows):
    """Reversed dual in the span, also for a rectangular row matrix."""
    if not rows:
        return ()
    b = fmpq_mat(rows)
    return rows_of((b * b.transpose()).inv() * b)[::-1]


def _size_reduce(rows):
    """Subtract earlier rows only. This preserves all prefix lattices."""
    orth, squares, _ = orthogonalize(rows)
    result = []
    for i, row in enumerate(rows):
        for j in reversed(range(i)):
            k = nearest(dot(row, orth[j]) / squares[j])
            if k:
                row = minus_multiple(row, k, result[j])
        result.append(row)
    return tuple(result)


def _split(rows, initial):
    """Fix the good HKZ suffix, recurse only on the reversed dual prefix.

    If t is not zero, the prefix has covolume strictly below one. Its
    dual has covolume above one, so the next prefix must be shorter.
    """
    reduced = hkz(rows)
    _, squares, _ = orthogonalize(reduced)
    volume2 = best = Q(1)
    t = 0
    for i, h in enumerate(squares, 1):
        volume2 *= h
        if volume2 < best:
            t, best = i, volume2
    if not t:
        return reduced, 0
    if not initial and t == len(rows):
        raise ArithmeticError("the prefix rank failed to decrease")
    dual, j = _split(_size_reduce(reverse_dual(reduced[:t])), False)
    return _size_reduce(reverse_dual(dual) + reduced[t:]), t - j


def split_lattice(rows):
    """Return the final basis and the rank to which Poisson is applied."""
    return _split(rows, True)


@dataclass(frozen=True)
class Geometry:
    prefix_orth: tuple
    prefix_sq: tuple
    suffix: tuple
    projected: tuple
    dual: tuple
    gso: tuple

    @property
    def k(self):
        return len(self.prefix_sq)

    def project(self, vector):
        return _parallel(vector, self.prefix_orth, self.prefix_sq)


@lru_cache(maxsize=1024)
def geometry(matrix, widths):
    """Partial Poisson transform and data for its orthogonal direct sum."""
    d = len(matrix)
    s, t = widths[:d], widths[d:]
    rows = []
    for i, row in enumerate(matrix):
        left = tuple(Q(int(i == j)) / s[j] for j in range(d))
        rows.append(left + tuple(-t[j] * row[j] for j in range(d)))
    for i in range(d):
        rows.append((Q(0),) * d + tuple(t[j] * (i == j) for j in range(d)))
    basis, k = split_lattice(tuple(rows))
    orth, squares, _ = orthogonalize(basis)
    dim = 2 * d
    dual = reverse_dual(basis[:k])
    suffix = basis[k:]
    projected = tuple(
        minus_multiple(v, 1, _parallel(v, orth[:k], squares[:k])) for v in suffix
    )
    gso = orthogonalize(projected + dual)
    expected = squares[k:] + tuple(1 / h for h in squares[:k][::-1])
    # Check the squared enumeration bound at theta = sqrt(D).
    penalty2 = prod(max(Q(1), dim / h) for h in expected)
    if gso[1] != expected or penalty2 > dim**dim:
        raise ArithmeticError("the transformed length bounds failed")
    return Geometry(orth[:k], squares[:k], suffix, projected, dual, gso)


@lru_cache(maxsize=32768)
def _unit(fraction, bits):
    # 'bits' is part of the cache key because Arb uses a global context.
    return acb(2 * fraction).exp_pi_i()


def unit(turns):
    return _unit(fractional(turns), ctx.prec)


@lru_cache(maxsize=65536)
def _gauss(norm2, bits):
    return (-arb.pi() * arb(norm2)).exp()


def gauss(norm2):
    return _gauss(norm2, ctx.prec)


@lru_cache(maxsize=2048)
def _weights(prefix_sq, lengths_sq, y_widths, radius2, bits):
    prefactor = arb(prod(y_widths)) / arb(prod(prefix_sq, start=Q(1))).sqrt()
    tail = gauss(Q(radius2, 2)) * prod(1 + arb(2 / h).sqrt() for h in lengths_sq)
    return prefactor, arb(0, tail.upper())


def transformed_points(data, linear, widths, centers, radius2, stats=None):
    """Yield exact squared lengths and phases inside the transformed ball.

    The two Poisson steps leave a shifted projected suffix and a shifted
    reversed dual prefix. Their Gaussian weights separate. Their phases
    generally do not: <u,Pt> includes all suffix/dual cross terms.
    """
    d = len(linear)
    t = widths[d:]
    c = tuple(-a / s for a, s in zip(centers[:d], widths[:d]))
    c += tuple(-w * v for w, v in zip(t, linear))
    xi = (Q(0),) * d + tuple(-b / w for b, w in zip(centers[d:], t))
    qc = minus_multiple(c, 1, data.project(c))
    shift = minus_multiple(qc, 1, data.project(xi))
    phase0 = dot(xi, qc)
    linear_coeff = tuple(dot(xi, v) for v in data.projected)
    linear_coeff += tuple(dot(u, c) for u in data.dual)
    start = len(data.suffix)
    cross = tuple(
        (i, j, dot(u, v))
        for i, u in enumerate(data.dual, start)
        for j, v in enumerate(data.suffix)
        if dot(u, v)
    )
    count = 0
    for z, norm2 in sphere(data.gso, shift, radius2):
        phase = phase0 + dot(z, linear_coeff)
        for i, j, a in cross:
            phase += a * (z[i] * z[j])
        yield norm2, phase
        count += 1
    if stats is not None:
        stats["points"] += count
        stats["theta"] += 1
        stats[f"k={data.k}"] += 1
        if cross:
            stats["coupled"] += 1


def gaussian_sum(matrix, linear, widths, centers, radius2, stats=None):
    """Enclose a Gaussian-weighted sum, including all omitted terms."""
    data = geometry(matrix, widths)
    t = widths[len(linear):]
    total = acb(0)
    for norm2, phase in transformed_points(data, linear, widths, centers, radius2, stats):
        total += gauss(norm2) * unit(phase)
    prefactor, error = _weights(data.prefix_sq, data.gso[1], t, radius2, ctx.prec)
    return prefactor * (total + acb(error, error))
