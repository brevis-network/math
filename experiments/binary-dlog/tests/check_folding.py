"""Synthetic rank, sign, indicator and transpose checks for paper/folding.tex."""

from itertools import product
from math import comb
from random import Random

random = Random(1237918)
F4 = range(4)
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (None, 1, 3, 2)
TRACE = (0, 0, 1, 1)


def vector_space(n):
    return list(product(F4, repeat=n))


def scale(t, v):
    return tuple(MUL[t][i] for i in v)


def plus(u, v):
    return tuple(x ^ y for x, y in zip(u, v))


def dot(u, v):
    a = 0
    for x, y in zip(u, v):
        a ^= MUL[x][y]
    return a


def action(f, u, v):
    return {z: (-1) ** TRACE[dot(v, z)] * f[plus(z, u)] for z in f}


def row_map(z, u, v, eta):
    i = next(i for i in range(len(u)) if u[i])
    t = MUL[z[i]][INV[u[i]]]
    w = plus(z, scale(t, u))
    return w[:i] + w[i + 1 :], MUL[t][eta ^ dot(v, w)]


def fold(f, u, v, eta):
    assert any(u) and dot(u, v) == 0
    result = {}
    for z, value in f.items():
        y, exponent = row_map(z, u, v, eta)
        result[y] = result.get(y, 0) + (-1) ** TRACE[exponent] * value
    return result


def rank(vectors, p):
    basis = {}
    for values in vectors:
        v = [i % p for i in values]
        for i in range(len(v)):
            x = v[i]
            if x == 0:
                continue
            if i not in basis:
                inverse = pow(x, -1, p)
                basis[i] = [e * inverse % p for e in v]
                break
            v = [(e - x * a) % p for e, a in zip(v, basis[i])]
    return len(basis)


def test_orbit():
    domain = vector_space(2)
    valid_count = 0
    for p in [3, 5, 101]:
        for k in [1, 2, 4]:
            examples = [
                [{x: int(x == y) for x in domain} for y in domain[:k]],
                [{x: random.randrange(p) for x in domain} for _ in range(k)],
                [{x: (-1) ** TRACE[dot(x, y)] for x in domain} for y in domain[:k]],
            ]
            for vectors in examples:
                assert rank((v.values() for v in vectors), p) == k
                overlap_sum = 0
                for u, v in product(domain, repeat=2):
                    translated = [action(w, u, v) for w in vectors]
                    overlap_sum += 2 * k - rank(
                        (w.values() for w in vectors + translated), p
                    )
                    if not any(u) or dot(u, v) != 0:
                        continue
                    orbit = [
                        action(w, scale(t, u), scale(t, v)) for t in F4 for w in vectors
                    ]
                    orbit_rank = rank((w.values() for w in orbit), p)
                    projection_ranks = 0
                    for eta in F4:
                        folded = [fold(w, u, v, eta) for w in vectors]
                        projection_ranks += rank((w.values() for w in folded), p)
                    assert orbit_rank == projection_ranks
                    valid_count += 1
                assert overlap_sum <= k**2 * len(domain)
    print("Conditional directions checked with three odd characteristics:", valid_count)


def random_fold(m):
    while True:
        u, v = [tuple(random.choices(F4, k=m)) for _ in range(2)]
        if any(u) and dot(u, v) == 0:
            return u, v, random.choice(F4)


def test_composition():
    domain = vector_space(4)
    delta = 2  # trace one in F_4
    for _ in range(32):
        params = [random_fold(4), random_fold(3)]
        f = {z: random.randrange(-1000, 1001) for z in domain}
        dual = {z: random.randrange(-1000, 1001) for z in vector_space(2)}
        compressed = fold(fold(f, *params[0]), *params[1])
        assert set(dual) == set(compressed)

        def composed(z, params=params):
            y, c = row_map(z, *params[0])
            y, d = row_map(y, *params[1])
            return y, c ^ d

        # Reconstruct two linear forms and a quadratic polynomial by interpolation.
        units = [tuple(int(j == i) for i in range(4)) for j in range(4)]
        columns = [composed(u)[0] for u in units]
        diag = []
        mixed = {}
        for i, u in enumerate(units):
            at_one = composed(u)[1]
            at_x = composed(scale(2, u))[1]
            square = at_x ^ MUL[2][at_one]
            diag.append((at_one ^ square, square))
            for j, v in enumerate(units[:i]):
                mixed[i, j] = composed(plus(u, v))[1] ^ at_one ^ composed(v)[1]
        count = {z: 0 for z in dual}
        adjoint = {}
        for z in domain:
            key = (0, 0)
            poly = 0
            for x, column, (linear, square) in zip(z, columns, diag):
                key = plus(key, scale(x, column))
                poly ^= MUL[x][linear] ^ MUL[MUL[x][x]][square]
            for (i, j), value in mixed.items():
                poly ^= MUL[MUL[z[i]][z[j]]][value]
            assert (key, poly) == composed(z)
            # Decode one trace with the difference of two equation counts.
            s = [sum(MUL[t][t] ^ t == (poly ^ a) for t in F4) for a in (0, delta)]
            sign = (s[0] - s[1]) // 2
            assert sign == (-1) ** TRACE[poly]
            count[key] += sign * f[z]
            adjoint[z] = sign * dual[key]
        assert count == compressed
        assert sum(f[z] * adjoint[z] for z in f) == sum(
            dual[y] * compressed[y] for y in dual
        )
    print("Two-stage linear maps, signed sums and exact transposes:", 32 * len(domain))


# S=(Z/2^12)[x]/(x^2+x+1).
P = 12
MOD = 1 << P
TEICH = [(0, 0), (1, 0), (0, 1), (MOD - 1, MOD - 1)]
ZERO, ONE = TEICH[0:2]


def add(x, y):
    return ((x[0] + y[0]) % MOD, (x[1] + y[1]) % MOD)


def mul(x, y):
    a, b = x
    c, d = y
    return ((a * c - b * d) % MOD, (a * d + b * c - b * d) % MOD)


def power(x, n):
    z = ONE
    for _ in range(n):
        z = mul(z, x)
    return z


def arbitrary_lift(y):
    return tuple((i + 2 * random.randrange(MOD // 2)) % MOD for i in TEICH[y])


def packed_mul(x, y):
    # F_(4^5) = F_4[T] / (T^5+T^2+1).
    z = [0] * 9
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i + j] ^= MUL[a][b]
    for i in range(8, 4, -1):
        z[i - 5] ^= z[i]
        z[i - 3] ^= z[i]
    return tuple(z[:5])


def encode(x):
    # Two packed row blocks and four distinct evaluation points.
    assert len(x) == 10
    points = [(0,) * 5, (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 2, 2, 3)]
    return sum((plus(x[:5], packed_mul(x[5:], z)) for z in points), ())


def coded_indicator(values):
    r = 2
    copies, total = (P + r - 1) // r, (P - 1) // 2
    choose = [comb(copies + i - 1, i) for i in range(total + 1)]
    B = encode(values)
    if any(values):
        assert sum(x != 0 for x in B) >= r
    fact = ONE
    inv = [ONE] + [ZERO] * total
    for y in B:
        z = mul(arbitrary_lift(y), arbitrary_lift(MUL[y][y]))
        fact = mul(fact, power(add(ONE, (-z[0], -z[1])), copies))
        coeffs = [mul((c, 0), power(z, i)) for i, c in enumerate(choose)]
        out = [ZERO] * (total + 1)
        for i, a in enumerate(inv):
            for j, b in enumerate(coeffs[: total - i + 1]):
                out[i + j] = add(out[i + j], mul(a, b))
        inv = out
    s = ZERO
    for z in inv:
        s = add(s, z)
    actual = mul(fact, s)
    return actual, fact


def test_indicator():
    for t in F4:
        y = t
        for _ in range(4):
            y = MUL[y][t]
        assert y ^ MUL[t][t] ^ 1
    for t in vector_space(5):
        if any(t):
            a = t
            for _ in range(10):
                a = packed_mul(a, a)
            assert a == t
    # Use arbitrary lifts, including nonzero even lifts at zeros.
    tests = [(0,) * 10] * 128 + [tuple(random.choices(F4, k=10)) for _ in range(1024)]
    tests += [tuple(int(i == j) for j in range(10)) for i in range(10)]
    nontrivial = 0
    for values in tests:
        actual, fact = coded_indicator(values)
        assert actual == (ZERO if any(values) else ONE)
        if not any(values):
            nontrivial += int(fact != ONE)
    assert nontrivial > 0
    print(
        "Encoded indicator checks:",
        len(tests),
        "good points needing correction:",
        nontrivial,
    )


def test_mixed():
    # A synthetic F_4 norm pencil.  No elliptic points or integer logs.
    axes = vector_space(2)
    rows = vector_space(3)
    u, v, eta = random_fold(3)
    masks = {}
    for a, b, c, d in vector_space(4):
        key = (a, b, c, d)
        vals = (a, 0, b, 0, 0, c, 0, 0, 0, d)
        masks[key] = coded_indicator(vals)[0][0]

    def plane(x, row):
        # Norm on F_4[X]/(X^2+X+T) where T has absolute trace one.
        i, j = x
        t, d, e = row
        return MUL[i][i] ^ MUL[i][j] ^ MUL[2][MUL[j][j]] ^ MUL[i][d] ^ MUL[j][e] ^ t

    def signed_mask(z, y, incidence):
        dest, phase = row_map(z, u, v, eta)
        r, s = plus(dest, y)
        counts = [
            sum(masks[incidence, r, s, MUL[w][w] ^ w ^ phase ^ delta] for w in F4)
            for delta in (0, 2)
        ]
        return (counts[0] - counts[1]) // 2

    # Independent raw table: point, boundary, two scalar arrays.
    rng = Random(2906)
    point, boundary, left, right, dual = [
        {x: rng.randint(-500, 500) for x in axes} for _ in range(5)
    ]
    full = {}
    for z in rows:
        t, d, e = z
        inter = sum(point[x] for x in axes if plane(x, z) == 0)
        bc = boundary[t, d] + boundary[t, e]
        full[z] = 5 * inter - 4 * bc - (1 if d == e else 5) * (left[t, d] + right[t, e])
    direct = fold(full, u, v, eta)
    out, back = ({x: 0 for x in axes} for _ in range(2))
    back_bc, back_l, back_r = ({x: 0 for x in axes} for _ in range(3))
    for y, z in product(axes, rows):
        t, d, e = z
        for x in axes:
            w = 5 * signed_mask(z, y, plane(x, z))
            out[y] += w * point[x]
            back[x] += w * dual[y]
        w = signed_mask(z, y, 0)
        out[y] -= 4 * w * (boundary[t, d] + boundary[t, e])
        back_bc[t, d] -= 4 * w * dual[y]
        back_bc[t, e] -= 4 * w * dual[y]
        count = -5 * w
        if d == e:
            count += 4 * w
        out[y] += count * (left[t, d] + right[t, e])
        back_l[t, d] += count * dual[y]
        back_r[t, e] += count * dual[y]
    assert out == direct
    data = [(back, point), (back_bc, boundary), (back_l, left), (back_r, right)]
    adj = sum(x[k] * z[k] for x, z in data for k in axes)
    assert adj == sum(out[y] * dual[y] for y in axes)
    assert any(out.values())
    print("Mixed 64-row norm pencil, signed folding, boundary and transpose: OK")


def test_carries():
    for _ in range(2000):
        b = random.randrange(2, 9)
        a = 2**b
        count = random.randrange(1, 25)
        total = random.randrange(1, 100)
        powers = []
        for j in range(b):
            e = [0] * count
            for _ in range(random.randrange(total + 1)):
                e[random.randrange(count)] += 1
            powers.append(e)
        packed = [sum(v << j for j, v in enumerate(xs)) for xs in zip(*powers)]
        start = [x // (a - 1) for x in packed]
        carries = start
        assert sum(carries) <= total
        for j, e in enumerate(powers):
            z = [u + v for u, v in zip(carries, e)]
            assert [v & 1 for v in z] == [(v % (a - 1) >> j) & 1 for v in packed]
            carries = [v // 2 for v in z]
            assert sum(carries) <= total
        assert carries == start
    print("Joint carry bounds:", 2000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    test_orbit()
    test_composition()
    test_indicator()
    test_carries()
    test_mixed()
