"""Exact transfer checks on toy fields below the sufficient parameter bounds.

Run from the workspace root with python3 -BS tests/check_transfer.py.
"""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.binary import Binary, Quadratic
from reference.circles import CircleSystem
from reference.curves import O, Quotient, choose_curve, neg
from reference.sections import pencil_jet, pencil_value, segre_jet
from reference.transfer import (transfer_apply, transfer_columns, transfer_forms,
                                transfer_roots)


def fiber(curve, base, y):
    """Find both points of F^{-1}(y) over k4, retaining double points."""
    if y is None:
        return O, neg(base)
    if base is O:
        pts = list(curve.fiber(y))
        return pts[0], pts[-1]
    # Intersect Y = y X + c with the cubic and divide by X + r once.
    # The remaining quadratic is X^2 + a X + b.
    k = curve.field
    r, s = base
    c = s ^ k.mul(r, y)
    a = curve.A ^ k.square(y) ^ y ^ r
    b = c ^ k.mul(a, r)
    x = k.mul(a, k.artin_schreier(k.div(b, k.square(a)))) if a else k.sqrt(b)
    return tuple((u, k.mul(y, u) ^ c) for u in (x, x ^ a))


def check_divisors(grid, forms):
    """Check the plane and all its intersection multiplicities using jets."""
    qu = grid.system.quotient
    k = Quadratic(qu.k2)
    curve = qu.E1.over(k)
    add, R = curve.add, qu.R
    minus_two = neg(add(R, R))
    fibers = {y: fiber(curve, grid.base, y) for y in grid.p}
    for y, pair in fibers.items():
        for P in pair:
            assert curve.contains(P)
            a, b = pencil_value(curve, P, grid.base)
            assert (k.div(a, b) if b else None) == y
    high = 0
    for y, (e, t, f) in zip(grid.p, forms):
        bar = None if y is None else qu.k2.bar(y)
        points = [add(P, R) for P in fibers[y]] + [add(P, minus_two) for P in fibers[bar]]
        for P, m in Counter(points).items():
            high = max(high, m)
            left = pencil_jet(curve, P, grid.base)
            right = pencil_jet(curve, add(P, R), grid.base)
            for a, b, c, d in segre_jet(k, left, right)[:m]:
                assert not (k.mul(e, a) ^ k.mul(t, b) ^ k.mul(qu.k2.bar(t), c) ^ k.mul(f, d))
    assert high >= 2


def check_matrix(grid):
    """Compare every integer coefficient with exhaustive projective roots."""
    system = grid.system
    k = system.quotient.k2
    q, n = k.q, k.order + 1
    forms = list(transfer_forms(grid))
    check_divisors(grid, forms)
    rows = transfer_roots(grid)
    columns = transfer_columns(grid)
    assert len(columns) == len(forms) == len(rows) == n
    assert all(len(col) == n for col in columns)
    counts = Counter()
    for i, (y, (e, t, f), row) in enumerate(zip(grid.p, forms, rows)):
        hits = set() if e else {None}
        for x in range(k.order):
            a = k.mul(t, x)
            if not (k.mul(e, k.norm(x)) ^ a ^ k.bar(a) ^ f):
                hits.add(x)
        assert len(hits) in (1, q+1)
        expected = {x: (q+1)//len(hits) for x in hits}
        assert len(row) == len(hits) and dict(row) == expected
        counts["point" if len(hits) == 1 else "norm" if e else "trace"] += 1
        for j, x in enumerate(grid.p):
            assert columns[j][i] == (q**3+1)*(x == y) - q*expected.get(x, 0)
        assert sum(col[i] for col in columns) == (q-1)**2*(q+1) > 0
    assert set(counts) == {"point", "trace", "norm"}
    values = [i**2 - 7*i - 11 for i in range(n)]
    assert transfer_apply(grid, values) == [
        sum(c*v for c, v in zip(row, values)) for row in zip(*columns)]
    # Compare with the original circle solution before imposing C.
    primitive = system.kernel().primitive(system.projection)
    p = [primitive.get(next(iter(grid.p[x])), 0) for x in grid.p]
    assert any(p) and all(v % system.L == 0 for v in transfer_apply(grid, p))
    print(dict(q=q, d=system.quotient.d, L=system.L, counts=dict(counts)))
    return p


def check_true_solution():
    """Evaluate the norm identity in roots of unity without taking logarithms."""
    q, d, L, u = 8, 6, 73, 64
    E, Q = choose_curve(Binary.first(3), d, require_four=True)
    initial = Quotient(E, Q, d)
    # Re-mark the quotient so that Y is an explicit lift with pi(Y)-Y=R.
    lift = Quotient(initial.E1, initial.R, len(initial.G))
    qu = Quotient(E, Q, d, lift.verify_orbit())
    grid, = CircleSystem(qu, L, u, substitute=False, single=True).grids
    p = check_matrix(grid)
    # The key order, including the position of infinity, is the only
    # information from the p dictionary used by the integer constraint.
    other, = CircleSystem(qu, L, u, substitute=True, single=True).grids
    other.p = {x: other.p[x] for x in reversed(other.p)}
    assert transfer_columns(other) == [c[::-1] for c in transfer_columns(grid)[::-1]]
    J, Y = lift.J, lift.preimage()
    curve = qu.E1.over(J)
    assert curve.add(Y, qu.R) == tuple(J.power(x, q) for x in Y)
    assert len(qu.K) == 2
    probes, norm = [], 1
    for V in qu.K:
        P = curve.add(Y, V)
        probes.append(J.div(*pencil_value(curve, P, grid.base)))
        norm = J.mul(norm, P[0] ^ qu.R[0])

    # div(x+x(R)) = [R]+[-R]-2[O] determines w(O). Both poles have
    # known weights, so the test retains the absolute constant at infinity.
    exponent = (q**d-1)//L
    w0 = J.power(norm, exponent*pow(q + pow(q, -1, L) - 2, -1, L))
    poles = J.power(w0, 1 + pow(q, -qu.iota[neg(grid.base)], L))
    scale = pow(u, 1 - qu.iota[grid.system.diff[grid.omega]], L)
    powers = {}
    for y in grid.p:
        product = 1
        if y is not None:
            # Evaluate (F+y)(F+bar(y)) using coefficients in k.
            for z in probes:
                value = J.square(z) ^ J.mul(y ^ qu.k2.bar(y), z) ^ qu.k2.norm(y)
                product = J.mul(product, value)
        ratio = J.power(product, exponent*pow(2, -1, L))
        powers[y] = J.power(J.mul(poles, ratio), scale)
        assert J.power(powers[y], L) == 1
    assert powers[None] != 1
    for y, row, v in zip(grid.p, transfer_roots(grid), p):
        left = 1
        for x, m in row:
            left = J.mul(left, J.power(powers[x], m))
        assert left == J.power(powers[y], (pow(q, -1, L) + q**2) % L)
        assert J.power(powers[None], v) == J.power(powers[y], p[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check_true_solution()
    for d, L in ((10, 11*31*41), (20, 41*61681)):
        qu = Quotient(*choose_curve(Binary.first(4), d, require_four=True), d)
        grid, = CircleSystem(qu, L, 4, substitute=False, single=True).grids
        assert (grid.base is O) == (d == 20)
        check_matrix(grid)
