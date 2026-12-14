"""Independent incidence checks of the common dual transfer on elliptic quartics.

Run python3 -BS -Werror tests/check_dual.py. The only imported project routines
are field and curve arithmetic. Matrices of counts are compared over Z after
clearing denominators. No logarithms, precomputed tables or solves are used.
"""

import sys
from itertools import product
from math import gcd
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.binary import Binary
from reference.curves import Quotient, choose_curve, neg, sigma, sign_key

UNIT = list(range(4))


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def check(bits, d):
    q = 1 << bits
    rho = q + 1
    qu = Quotient(*choose_curve(Binary.first(bits), d, require_four=True), d)
    k = qu.k2
    add = qu.E12.add
    z = next(t for t in qu.T1 if t and not t[0])
    r0 = qu.R
    omega = next(t for t in qu.Gamma if add(t, sigma(t, k)) == z
                 and add(t, neg(sigma(t, k))) == r0)
    labels = sorted(t for t in {add(t, t) for t in qu.T1} if t and sign_key(t) == t)
    table = [[k.mul(i, j) for j in range(q*q)] for i in range(q*q)]

    def dot(u, v):
        return table[u[0]][v[0]] ^ table[u[1]][v[1]] ^ table[u[2]][v[2]] ^ table[u[3]][v[3]]

    def vec(a, v):
        return [dot(row, v) for row in a]

    def mm(a, b):
        return [[dot(row, col) for col in transpose(b)] for row in a]

    def normal(v):
        c = k.inv(next(x for x in v if x))
        return [table[c][x] for x in v]

    def inverse(a):
        rows = [row + [int(j == i) for j in UNIT] for i, row in enumerate(a)]
        for i in UNIT:
            if (p := next((h for h in range(i, 4) if rows[h][i]), None)) is None:
                return None
            rows[i], rows[p] = rows[p], rows[i]
            rows[i] = normal(rows[i])
            for j in UNIT:
                if j != i:
                    rows[j] = [x ^ table[rows[j][i]][y]
                               for x, y in zip(rows[j], rows[i], strict=True)]
        return [r[4:] for r in rows]

    def outer(u, v):
        a, b = (1, 0) if u is None else (u, 1)
        c, e = (1, 0) if v is None else (v, 1)
        return [table[b][e], table[a][c], table[a][e], table[b][c]]

    def pencil(t):
        return None if t is None or t == z else k.div(t[1] ^ z[1], t[0]) ^ k.w

    def x(t):
        return None if t is None else t[0]

    def embed(t):
        u = add(t, neg(omega))
        return outer(x(u), x(add(u, r0)))

    def frame(tuples):
        """Find the unique projectivity on a projective frame and check every point."""
        rng = Random(120412 + len(tuples))
        for _ in range(100):
            idx = rng.sample(range(len(tuples)), 5)
            a, b = (transpose([tuples[i][j] for i in idx[:4]]) for j in (0, 1))
            ai, bi = inverse(a), inverse(b)
            if ai is None or bi is None:
                continue
            c, e = tuples[idx[4]]
            u, v = vec(ai, c), vec(bi, e)
            if 0 in u or 0 in v:
                continue
            ratio = [k.div(v[i], u[i]) for i in UNIT]
            mat = mm([[table[r][y] for r, y in zip(ratio, row, strict=True)] for row in b], ai)
            assert all(normal(vec(mat, c)) == normal(e) for c, e in tuples)
            return mat
        raise ArithmeticError("failed to find a projective frame")

    def incidences(images, points):
        poles = [[v[1], v[0], v[3], v[2]] for v in images]
        return [[j for j, w in enumerate(points) if not dot(v, w)] for v in poles]

    def pos(value):
        return q if value is None else value

    def cell(t, u):
        a, b = pos(pencil(t)), pos(pencil(u))
        assert 0 <= a <= q and 0 <= b <= q
        return a*rho + b

    a = r0[0]
    b = add(r0, r0)[0]
    h = table[a][b]
    aa = table[a][a]
    l0 = [[h, 1, 0, 0], [qu.E1.B, h, 0, 0], [0, 0, aa, h], [0, 0, h, aa]]
    xs = [outer(i, k.bar(i)) for i in range(q*q)] + [outer(None, None)]
    coords = [*range(q), None]
    ys = [outer(i, j) for i, j in product(coords, repeat=2)]
    boundary = {xs.index(normal(embed(t))): t for t in qu.T1}
    assert len(boundary) == len(qu.T1)
    special = {cell(t, add(t, neg(r0))): t for t in qu.Gamma if add(t, sigma(t, k)) == z}
    assert len(special) == len(qu.G)
    delta = [rho if i in boundary else 1 for i in range(len(xs))]
    weight = [rho if i in special else 1 for i in range(len(ys))]
    k0 = incidences([vec(l0, v) for v in xs], xs)
    assert all(len(row)*delta[i] == rho for i, row in enumerate(k0))
    assert all(i in k0[j] for i, row in enumerate(k0) for j in row)
    common = None
    ntests = 0
    for r in labels:
        samples = [(embed(t), outer(pencil(add(t, r)), pencil(add(t, neg(r))))) for t in qu.Gamma]
        f = frame(samples)
        l1 = mm(mm(f, l0), inverse(f))
        if common is None:
            common = l1
        assert common == l1
        kd = incidences([vec(l1, v) for v in ys], ys)
        assert all(len(row) == rho + q*(i in special) for i, row in enumerate(kd))
        assert all(i in kd[j] for i, row in enumerate(kd) for j in row)
        grid = incidences(ys, [vec(f, v) for v in xs])
        assert all(len(row)*weight[i] == rho for i, row in enumerate(grid))
        # Form rho M_r explicitly, including double boundary corrections.
        m = [[0]*len(xs) for _ in ys]
        for i, row in enumerate(grid):
            for j in row:
                m[i][j] = rho
        for j, t in boundary.items():
            u, v = divmod(cell(add(t, r), add(t, neg(r))), rho)
            for i in range(rho):
                m[u*rho+i][j] -= q
                m[i*rho+v][j] -= q
        for j, col in enumerate(transpose(m)):
            sums = [sum(col[k:k+rho]) for k in range(0, len(ys), rho)]
            sums += [sum(col[k::rho]) for k in range(rho)]
            assert all(h0*delta[j] == rho for h0 in sums)
        # P(M_r Delta K_0 + K' W M_r) = 0 iff all mixed differences vanish.
        coeffs = []
        for i, row in enumerate(m):
            new = [0]*len(xs)
            for j, xj in enumerate(row):
                if xj:
                    for u in k0[j]:
                        new[u] += xj*delta[j]
            for u in kd[i]:
                for j, xj in enumerate(m[u]):
                    new[j] += weight[u]*xj
            coeffs.append(new)
        for i, row in enumerate(coeffs):
            u, v = divmod(i, rho)
            assert all(xj+coeffs[0][j] == coeffs[u*rho][j]+coeffs[v][j]
                       for j, xj in enumerate(row))
            ntests += len(row)

    # On square base fields, also check that the character vector is annihilated.
    character = "skipped (nonsquare q)"
    if bits % 2 == 0:
        u = 1 << (bits//2)
        modulus = u**d - 1
        for p in range(2, 2*q+1):
            while modulus % p == 0:
                modulus //= p
        assert modulus > 1 and gcd(rho, modulus) == 1
        g = [0]*rho
        for t in special.values():
            j = qu.iota[add(t, neg(sigma(t, k)))]
            g[pos(pencil(t))] += pow(u, -j, modulus)
        h0 = [g[i]+g[j] for i, j in product(range(rho), repeat=2)]
        psi = [(v*pow(w, -1, modulus)) % modulus for v, w in zip(h0, weight, strict=True)]
        assert gcd(modulus, *psi) == 1
        assert all(sum(psi[i::rho]) % modulus == sum(psi[i*rho:(i+1)*rho]) % modulus == 0
                   for i in range(rho))
        zvec = [sum(h0[j] for j in row) for row in kd]
        total = sum(zvec)
        for i, row in enumerate(zvec):
            ih, iv = divmod(i, rho)
            centered = rho*rho*row + total - rho*(
                sum(zvec[ih*rho:(ih+1)*rho]) + sum(zvec[iv::rho])
            )
            assert ((q**3+1)*rho*rho*psi[i]+q*centered) % modulus == 0
        character = f"modulus {modulus}"
    print(f"q={q}  d={d}  grids={len(labels)}  integer entries={ntests}  character test {character}")
    return ntests


if __name__ == "__main__":
    assert __debug__
    total = sum(check(*pair) for pair in ((3, 8), (3, 12), (4, 8), (4, 10), (4, 12),
                                          (4, 16), (4, 20), (4, 24)))
    print(f"{total} entries checked")
