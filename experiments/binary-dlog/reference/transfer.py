"""The integer transfer constraint for S = R_* (research/faster_spectrum.md).

Rows and columns are indexed by the keys of grid.p, including infinity.
The coefficients depend only on the small curve, its pencil and the shift.
"""

from .curves import O, neg
from .kernel import solve
from .sections import roots


def _line(k, P, Q):
    """Coefficients of a projective line through two distinct cubic points."""
    if P == Q:
        raise ValueError("the transfer line needs two distinct points")
    if P is O or Q is O:
        return 1, 0, (Q if P is O else P)[0]
    x, y = P
    u, v = Q
    return y ^ v, x ^ u, k.mul(x, v) ^ k.mul(y, u)


def _change_of_basis(grid):
    """Interpolate the four translated products in the original Segre basis."""
    qu = grid.system.quotient
    k, R, add = qu.k2, qu.R, qu.E12.add
    R2 = add(R, R)
    # The poles of the slope pencil are O and -base. For the horizontal
    # pencil they coincide, and both copies of the line ratio are needed.
    poles = (O, neg(grid.base))
    top = [_line(k, add(P, R), add(P, neg(R2))) for P in poles]
    bottom = [_line(k, P, add(P, neg(R))) for P in poles]

    def product(lines, U):
        x, y = U
        a, b = (k.mul(r, x) ^ k.mul(s, y) ^ t for r, s, t in lines)
        return k.mul(a, b)

    samples = []
    # Sampling over k2 also works when a toy curve has too few k-points.
    for U in qu.Gamma:
        t = add(U, grid.omega)
        x, z, v, w = (grid.labels[add(t, V)] for V in (O, R, neg(R), R2))
        if None in (x, z, v, w):
            continue
        den = product(bottom, U)
        if not den:
            continue
        g = k.div(product(top, U), den)
        # g times (v-y)(w-bar(y)) has precisely the required translated
        # divisor, with g alone for y=infinity. The fifth sample checks
        # consistency and forces rank four by the degree of the quartic.
        samples.append(([k.mul(x, z), x, z, 1],
                        [k.mul(g, k.mul(v, w)), k.mul(g, v), k.mul(g, w), g]))
        if len(samples) == 5:
            break
    if len(samples) < 5:
        raise ValueError("too few regular points for transfer interpolation")
    return [solve(k, (row + [rhs[j]] for row, rhs in samples), 4)
            for j in range(4)]


def transfer_forms(grid):
    """Yield the Hermitian plane equations in row order."""
    k = grid.system.quotient.k2
    products = _change_of_basis(grid)
    for y in grid.p:
        if y is None:
            plane = products[3]
        else:
            z, n = k.bar(y), k.norm(y)
            plane = [a ^ k.mul(b, z) ^ k.mul(c, y) ^ k.mul(d, n)
                     for a, b, c, d in zip(*products)]
        dual = [k.bar(plane[i]) for i in (0, 2, 1, 3)]
        if plane != dual:
            i = next(i for i, value in enumerate(plane) if value)
            if any(k.mul(a, dual[i]) != k.mul(b, plane[i]) for a, b in zip(plane, dual)):
                raise ArithmeticError("transfer plane does not descend")
            plane = [a ^ b for a, b in zip(plane, dual)]
        e, t, tbar, f = plane
        if e >= k.q or f >= k.q or tbar != k.bar(t) or not any(plane):
            raise ArithmeticError("invalid Hermitian transfer form")
        yield e, t, f


def transfer_roots(grid):
    """Sparse rows of A as tuples of (projective label, multiplicity)."""
    k = grid.system.quotient.k2
    return [tuple(roots(k, form)) for form in transfer_forms(grid)]


def transfer_apply(grid, values):
    """Apply C to an integer vector in grid.p order without expanding C."""
    q = grid.system.quotient.k.order
    if len(values) != len(grid.p):
        raise ValueError("expected one entry for each projective point")
    p = dict(zip(grid.p, values))
    return [(q**3 + 1)*v - q*sum(m*p[x] for x, m in row)
            for v, row in zip(values, transfer_roots(grid))]


def transfer_columns(grid) -> list[list[int]]:
    """Return the dense integer columns of C = (q^3 + 1)I - qA."""
    q = grid.system.quotient.k.order
    index = {x: j for j, x in enumerate(grid.p)}
    columns = [[0]*len(index) for _ in index]
    for i, row in enumerate(transfer_roots(grid)):
        columns[i][i] = q**3 + 1
        for x, m in row:
            columns[index[x]][i] -= q*m
    return columns
