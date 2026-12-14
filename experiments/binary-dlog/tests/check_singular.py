"""Recover a singular-grid ratio before using the independent reference solution.

Run python3 -B -Werror tests/check_singular.py. Requires NumPy and python-flint.
In this check the signs and translations are reduced to orbit sums. The
auxiliary field is smaller than the uniform sufficient size for interpolation.
"""

import sys
from pathlib import Path

import numpy as np
from flint import nmod_mat

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.binary import Binary
from reference.circles import CircleSystem
from reference.curves import Curve, Quotient, neg, sign_key
from reference.kernel import kernel_line


def proj(z):
    if z is None:
        return (1, 0)
    return z, 1


def cert(R, r, p, partner):
    k = Binary(67)
    E = Curve(k, 0, 33)
    assert E.exact_order(R, 60)
    qu = Quotient(E, R, 60, marked=R)
    assert qu.E1 == E and qu.k2.trace_one == 32 and len(qu.G) == 60
    sys = CircleSystem(qu, 151 * 331, 8, single=True, substitute=False)
    G = sys.grids[0]
    h = 65
    K = qu.k2
    add = qu.E12.add
    Z = G.b
    assert Z == (0, 37) and len(qu.T1) == 70 and r in sys.twice
    # Obtain induced projectivity just from the three rational labels.
    ids = [None, *range(4096)]
    equations = []
    for t in qu.T1[:3]:
        source = proj(G.labels[t])
        target = proj(G.labels[add(t, Z)])
        equations.append([K.mul(y, x) for y in target[::-1] for x in source])
    ma, mb, mc, md = kernel_line(K, equations, 4)

    def T(z):
        x, y = proj(z)
        v = K.mul(mc, x) ^ K.mul(md, y)
        return K.div(K.mul(ma, x) ^ K.mul(mb, y), v) if v else None

    assert all(T(G.labels[t]) == G.labels[add(t, Z)] for t in qu.Gamma)

    def bar(z):
        return K.bar(z) if z is not None else None

    orbs = {}
    for z in ids:
        orb = frozenset((z, T(z), bar(z), T(bar(z))))
        assert T(T(z)) == z and bar(T(z)) == T(bar(z))
        orbs.setdefault(orb, len(orbs))
    cols = {z: j for orb, j in orbs.items() for z in orb}
    n = len(orbs)
    assert n == 1057
    pairs = sys.div2[Z]
    ix = {t: j for j, dt in enumerate(pairs) for t in dt}
    perm = [ix[add(t, Z)] for t, _ in pairs]
    assert perm[0] == 0 and sum(i == a for i, a in enumerate(perm)) == 1
    rows = []
    for i in range(1, h):
        for j in range(i, h):
            if (i, j) <= tuple(sorted((perm[i], perm[j]))):
                rows.append((i, j))
    assert len(rows) == n - 1
    W = np.ones((h, h), dtype=np.int64)
    f = np.zeros(h, dtype=np.int64)
    uh = (8 - (8**60 - 1) * pow(60 * 8**59, -1, p * p)) % (p * p)
    assert pow(uh, 60, p * p) == 1
    for t in qu.Gamma:
        if sys.trace[t] == Z:
            W[ix[t], ix[add(t, neg(R))]] = h
            f[ix[t]] += pow(uh, -qu.iota[sys.diff[t]], p * p)
    lift = (f[:, None] + f[None, :]) * (h // W) % (p * p)
    psi = lift % p
    assert np.all(psi.sum(axis=0) % p == 0)
    rhs = np.array([psi[i, j] for i, j in rows] + [0])

    def build(u):
        # Build the full original grid by taking circle intersections.
        A = np.zeros((h, h, n), dtype=np.int64)
        for i, D in enumerate(pairs):
            U = tuple(add(t, neg(u)) for t in D)
            for j, V in enumerate(pairs):
                _, points = G.circle(U + tuple(add(t, u) for t in V))
                assert len(points) == (h if W[i, j] == 1 else 1)
                for z, _ in points:
                    A[i, j, cols[z]] += h
        for t in qu.T1:
            i = ix[add(t, u)]
            j = ix[add(t, neg(u))]
            z = cols[G.labels[t]]
            # Remove eta=q/h per horizontal and vertical incidence.
            A[i, :, z] -= 64
            A[:, j, z] -= 64
        assert np.array_equal(A, A.transpose(1, 0, 2))
        assert np.array_equal(A, A[perm, :, :][:, perm, :])
        assert np.all(A.sum(axis=0) == A[0].sum(axis=0))
        square = np.vstack([A[i, j, :] for i, j in rows] + [A[0].sum(axis=0)])
        return A.reshape(h * h, n), square

    A, S = build(r)
    F = nmod_mat(S.tolist(), p)
    det2 = int(nmod_mat(S.tolist(), p * p).det())
    assert det2 % p == 0 and det2 != 0
    KER, kn = F.nullspace()
    assert kn == 1
    v = np.array([int(KER[i, 0]) for i in range(n)])
    assert not (A @ v % p).any()

    # Solve the augmented homogeneous system without using any partner grid.
    aug = nmod_mat(np.column_stack((S, (-rhs) % p)).tolist(), p)
    basis, free = aug.nullspace()
    assert (det2, kn, free) == {331: (8275, 1, 2), 151: (17516, 1, 1)}[p]
    print(f"q=64  R={R}  r={r}  modulus={p}  kernel={kn}  augmented nullity={free}")
    B, C = build(partner)
    flat = psi.ravel()
    weights = W.ravel()
    candidate = next((j for j in range(free) if int(basis[n, j])), None)
    if candidate is not None:
        x = np.array([int(basis[i, candidate]) for i in range(n)], dtype=np.int64)
        x = x * pow(int(basis[n, candidate]), -1, p) % p
        assert np.array_equal(A @ x % p, flat)
        v = v * pow(int(next(i for i in v if i)), -1, p) % p
        assert np.all(A @ v % p == 0)
        # The one gradient row. Neither a lift of Psi nor the true preimage is needed.
        gradient = (((A @ v // p) % p) * weights) @ B % p
        slope = int(gradient @ v) % p
        assert slope == 279
        corrected = (x - int(gradient @ x) % p * pow(slope, -1, p) * v) % p
        assert int(gradient @ corrected) % p == 0

        def ratio(y):
            a = A @ y % (p * p)
            b = B @ y % (p * p)
            h1, h2 = int((a * weights) @ a) % (p * p), int((a * weights) @ b) % (p * p)
            assert h1 % p == 0 and h2 % p == 0
            return (h2 // p) * pow(h1 // p, -1, p) % p

        results = [ratio((corrected + j * v) % p) for j in (0, 1, 2)]
        assert results == [112, 67, 263]
        assert all(
            np.array_equal(
                (z - int(gradient @ z) % p * pow(slope, -1, p) * v) % p, corrected
            )
            for z in ((corrected + j * v) % p for j in range(p))
        )
        print(f"gradient slope={slope}  three uncorrected readings={results}")
        print(
            f"all {p} preimages give {ratio(corrected)} after enforcing one linear equation"
        )
    else:
        assert p == 151
        print("no normalized preimage, switching the anchor")

    # Compute the annihilator test using only residues. Retain two images
    # per grid. No lifted weights or corrected point enter this solve.
    labels = sorted({sign_key(z) for z in sys.twice if z})
    directions = []
    samples = []
    for label in labels:
        if label == sign_key(r):
            mat = A
        elif label == sign_key(partner):
            mat = B
        else:
            mat, _ = build(label)
        directions.append(mat @ v % p)
        if candidate is not None:
            samples.append(mat @ x % p)
    span, rank = nmod_mat(np.array(directions).tolist(), p).rref()
    echelon = np.array(span.tolist(), dtype=np.int64)[:rank]
    pivots = [int(np.flatnonzero(row)[0]) for row in echelon]
    residual = (flat - flat[pivots] @ echelon) % p
    if candidate is not None:
        j = int(np.flatnonzero(residual)[0])
        dual = np.zeros_like(flat)
        dual[j] = 1
        dual[pivots] = -echelon[:, j]
        dual = dual * pow(int(residual[j]), -1, p) % p
        assert dual @ flat % p == 1 and not (np.array(directions) @ dual % p).any()
        ratios = np.array(samples) @ dual % p
        assert ratios[labels.index(sign_key(partner))] == 112
        assert ratios[labels.index(sign_key(r))] == 1
        ix0 = int(np.flatnonzero(v)[0])
        step = int(corrected[ix0]-x[ix0]) % p
        assert v[ix0] == 1 and np.array_equal((x+step*v) % p, corrected)
        for image, diff, y in zip(samples, directions, ratios, strict=True):
            assert np.array_equal((image+step*diff) % p, flat*y % p)
        print(f"dual rank={rank}, all {len(labels)} ratios independent of preimage, "
              f"dual nonzeros={np.count_nonzero(dual)}")
    else:
        assert not residual.any()
        print(f"dual rank={rank}, Psi belongs to the image span of {len(labels)} grids")

    # Only now use a second full matrix solve to check the result.
    cf = nmod_mat(C.tolist(), p)
    truth = cf.solve(nmod_mat(rhs[:, None].tolist(), p))
    t = np.array([int(truth[i, 0]) for i in range(n)], dtype=np.int64)
    assert np.array_equal(B @ t % p, flat)
    j = next(j for j, z in enumerate(flat) if z)
    scale = int((A @ t)[j]) * pow(int(flat[j]), -1, p) % p
    assert np.array_equal(A @ t % p, scale * flat % p)
    assert scale == {331: 133, 151: 0}[p]
    if candidate is not None:
        assert scale * ratio(corrected) % p == 1
        assert np.array_equal(corrected, t * pow(scale, -1, p) % p)
    print(f"independent reverse ratio={scale}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cert((48, 31), (38, 2450), 331, (47, 3012))
    cert((57, 17), (47, 3012), 151, (38, 2450))
