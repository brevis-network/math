"""Synthetic polynomial checks, no field logarithm inputs or computations.
The small example uses b=2, q=16 as a size parameter, h=2, and two homogeneous equations.
"""

from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")

# R=(Z/64)[w]/(w^2+w+1), with lifts of GF(4). Labels u+2v mean u+v w mod 2.
p = 6
mod = 1 << p
m = mod - 1
zero = (0, 0)
one = (1, 0)
vals = [zero, one, (0, 1), (m, m)]


def add(a, b):
    return ((a[0] + b[0]) & m, (a[1] + b[1]) & m)


def mul(a, b):
    x, y = a
    z, w = b
    return ((x * z - y * w) & m, (y * z + x * w - y * w) & m)


def mulnum(a, c):
    return (a[0] * c & m, a[1] * c & m)


def ringpow(x, n):
    a = one
    for _ in range(n):
        a = mul(a, x)
    return a


def residue(x):
    return (x[0] & 1) + 2 * (x[1] & 1)


def fmul(a, b):
    return residue(mul(vals[a], vals[b]))


def lin(row, xyz):
    x, y, t = xyz
    return fmul(row[0], x) ^ fmul(row[1], y) ^ fmul(row[2], t)


# Encode B0+B1 X in GF(4)[U]/(U^3+U+1) at X=0,1,w,U.
# The last point contributes B0 and B1 as two basis coordinates.
assert all((fmul(fmul(i, i), i) ^ i ^ 1) != 0 for i in range(4))
B0 = (1, 1, 1)
B1 = (2, 3, 1)


def combine(t):
    return tuple(a ^ fmul(b, t) for a, b in zip(B0, B1))


rows = [B0, combine(1), combine(2), B1]
weights = [2, 1, 1, 1]


def failures(u, v):
    return sum(z != 0 for z in (u, u ^ v, u ^ fmul(2, v), u, v))


minimum = min(failures(u, v) for u, v in product(range(4), repeat=2) if u or v)
assert minimum == 3
print("synthetic code minimum distance", minimum, flush=True)


# Use non-multiplicative coefficient lifts deliberately.
def lifted(j, k, i):
    f = rows[j][k]
    if not f:
        return zero
    a, b = vals[f if i == 0 else fmul(f, f)]
    return ((a + 2 * (1 + j + 2 * k + i)) & m, (b + 2 * (j * k + i + 1)) & m)


def Z(j, xyz):
    u = one
    for i in range(2):
        v = zero
        for k, x in enumerate(xyz):
            v = add(v, mul(lifted(j, k, i), ringpow(vals[x], 1 << i)))
        u = mul(u, v)
    return u


def indicator(powers, degree):
    # [Z^v] P and [Z^u]Q, using only integer arithmetic for the binomials.
    P = {
        v: (-1) ** sum(v) * prod(comb(r, i) for r, i in zip(powers, v))
        for v in product(*(range(r + 1) for r in powers))
    }
    Q = {
        u: prod(comb(r + i - 1, i) for r, i in zip(powers, u))
        for u in product(range(degree + 1), repeat=len(powers))
        if sum(u) <= degree
    }
    H = defaultdict(int)
    for v, c in P.items():
        for u, d in Q.items():
            key = tuple(i + j for i, j in zip(u, v))
            H[key] = (H[key] + c * d) & m
    return {u: x for u, x in H.items() if x}


def eval_poly(H, z):
    x = zero
    for u, c in H.items():
        v = (c, 0)
        for a, b in zip(z, u):
            v = mul(v, ringpow(a, b))
        x = add(x, v)
    return x


effective = [2 * x for x in weights]
H = indicator(effective, (p - 1) // 2)
full = indicator([3 * x for x in weights], (p - 1) // 2)
short = indicator(effective, (p - 1) // 2 - 1)
assert max(map(sum, H)) <= sum(effective) + (p - 1) // 2
print("terms", len(H), "maximum total degree", max(map(sum, H)), flush=True)
truth = {}
wrong = []
for X in product(range(4), repeat=3):
    z = [Z(j, X) for j in range(4)]
    good = lin(B0, X) == lin(B1, X) == 0
    truth[X] = int(good)
    if good:
        assert all(not (a % 4 or b % 4) for a, b in z)
    else:
        assert sum(k for k, v in zip(weights, z) if residue(v)) >= minimum
    for poly in [H, full]:
        assert eval_poly(poly, z) == (int(good), 0)
    if eval_poly(short, z) != (int(good), 0):
        wrong.append(X)
print(
    "all 64 indicator values verified for both repetition counts; too-short failures",
    len(wrong),
    flush=True,
)


@cache
def local(i, u):
    if not sum(u):
        return {(0, 0, 0): one}
    j = next(j for j, x in enumerate(u) if x)
    v = list(u)
    v[j] -= 1
    old = local(i, tuple(v))
    now = defaultdict(lambda: zero)
    for a, x in old.items():
        for k in range(3):
            b = list(a)
            b[k] += 1
            b = tuple(b)
            now[b] = add(now[b], mul(x, lifted(j, k, i)))
    return {b: y for b, y in now.items() if y != zero}


# Explicitly enumerate monomial pairs only as a small oracle for the compressed transfer.
T = defaultdict(lambda: zero)
paths = 0
for u, c in H.items():
    d = sum(u)
    for a, x in local(0, u).items():
        for b, y in local(1, u).items():
            E = tuple(r + 2 * s for r, s in zip(a, b))
            z = tuple(e % 3 for e in E)
            s0 = tuple(e // 3 for e in E)
            s1 = tuple((r + t) // 2 for r, t in zip(a, s0))
            assert max(sum(s0), sum(s1)) <= d
            for k in range(3):
                assert a[k] + s0[k] == (z[k] & 1) + 2 * s1[k]
                assert b[k] + s1[k] == (z[k] >> 1) + 2 * s0[k]
            key = (z, sum((e != 0) << i for i, e in enumerate(E)))
            T[key] = add(T[key], mulnum(mul(x, y), c))
            paths += 1
print(
    "canonical polynomial carry paths", paths, "frequency/mask keys", len(T), flush=True
)


def transform(f, transpose=False):
    out = [zero] * 4
    for mask in range(8):  # coordinate is zero iff its bit is set
        ins, outs = (1, 0) if transpose else (0, 1)
        xs = [0] if (mask >> ins) & 1 else [1, 2, 3]
        ys = [0] if (mask >> outs) & 1 else [1, 2, 3]
        freq = []
        for i in range(3):
            z = zero
            for x in xs:
                z = add(z, mulnum(ringpow(vals[x], i), f[x]))
            freq.append(z)
        for (z, occupied), coef in T.items():
            if mask & occupied:
                continue
            if z[2]:
                continue
            a = mul(freq[z[ins]], mulnum(coef, 1 if mask & 4 else 3))
            for y in ys:
                out[y] = add(out[y], mul(a, ringpow(vals[y], z[outs])))
    assert all(y == 0 for x, y in out)
    return [x if x < mod // 2 else x - mod for x, y in out]


for tr in [True, False]:
    tests = [[int(j == i) for i in range(4)] for j in range(4)] + [
        [1, -1, -1, 1],
        [-1, 0, 1, -1],
        [1] * 4,
        [-1] * 4,
    ]
    for f in tests:
        want = [
            sum(
                f[x] * truth[(y, x, t) if tr else (x, y, t)]
                for x, t in product(range(4), repeat=2)
            )
            for y in range(4)
        ]
        assert transform(f, tr) == want
print("8 strata with forward and transposed signed tests passed")
checks = 0
for b in range(1, 6):
    for A in product(range(4), repeat=b):
        e = sum(x << i for i, x in enumerate(A))
        N = (1 << b) - 1
        accepted = []
        for c in range(4):
            v = c
            digits = 0
            for i, a in enumerate(A):
                digits |= ((v + a) & 1) << i
                v = (v + a) // 2
            if v == c and digits != N:
                accepted.append((c, digits))
        assert accepted == [divmod(e, N)]
        checks += 1
print("exhaustive short-chain checks", checks)
# A sharp low-precision edge test. Encode x+1 three times by a constant RS word.
# The 3 equalities form 6 identical factors after twice repeating the same lifts.
exact = indicator([6], 2)
short = indicator([6], 1)
z_good = mul(add(one, one), add(one, one))
assert z_good == (4, 0)
assert eval_poly(exact, [z_good]) == one
assert eval_poly(short, [z_good]) == (49, 0)
assert eval_poly(exact, [one]) == zero
assert eval_poly({v: d for v, d in exact.items() if sum(v) < 3}, [one]) == one
print(
    "endpoint: degree-2 inverse gives 1, degree-1 gives 49 mod 64; truncating final product accepts x=0"
)


# Separate two-layer contraction on the all-nonzero chart. Keep the old and
# next carries locally. No enumeration of pairs of local monomials here.
@cache
def simplex(v, cap):
    if v == 0:
        return [()]
    return [(c,) + t for c in range(cap + 1) for t in simplex(v - 1, cap - c)]


weights_f = [-1, 1, -1, 1]
hat = []
for u in range(3):
    z = zero
    for x in (1, 2, 3):
        z = add(z, mulnum(ringpow(vals[x], u), weights_f[x]))
    hat.append(z)
outfreq = [zero] * 3
visits = 0
for key, coef in H.items():
    d = sum(key)
    low = local(0, key)
    high = local(1, key)
    for sx, sy, st in simplex(3, d):
        # Here local forms are homogeneous, so adding the two digit laws
        # implies d - ||s0||_1 <= 2 (internal digits are both zero).
        if sx + sy + st < d - 2:
            continue
        agg = defaultdict(lambda: zero)
        for (u, v, t), p0 in low.items():
            if (t + st) & 1:
                continue
            inp = (u + sx) & 1
            out = (v + sy) & 1
            nx = (u + sx) // 2
            ny = (v + sy) // 2
            nt = (t + st) // 2
            for top in range(2 - inp):
                idx = (nx, ny, nt, out, top)
                agg[idx] = add(agg[idx], mul(p0, hat[inp + 2 * top]))
        visits += len(agg)
        for (nx, ny, nt, out, top), w0 in agg.items():
            for hit in range(2 - out):
                p1 = high.get((top + 2 * sx - nx, hit + 2 * sy - ny, 2 * st - nt))
                if p1 is None:
                    continue
                v = out + 2 * hit
                outfreq[v] = add(outfreq[v], mulnum(mul(w0, p1), coef * 3))
for y in (1, 2, 3):
    acc = zero
    for v, val in enumerate(outfreq):
        acc = add(acc, mul(val, ringpow(vals[y], v)))
    wanted = sum(
        weights_f[x] * truth[(x, y, t)] for x, t in product((1, 2, 3), repeat=2)
    )
    assert acc == (wanted & m, 0)
print(
    "layered contraction on nonzero chart matched, merged intermediate records", visits
)
