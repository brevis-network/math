#!/usr/bin/env python3
"""Check Tate series and regularized quotients through degree seven in small fields."""

from itertools import product
from functools import cache
from math import prod, comb


def field(p, poly):
    d = len(poly)
    q = p**d

    def digits(n):
        return [(n // (p**i)) % p for i in range(d)]

    def normalize(v):
        for i in range(len(v) - 1, d - 1, -1):
            for j in range(d):
                v[i - d + j] -= v[i] * poly[j]
        return sum(v[i] % p * p**i for i in range(d))

    def multiply(a, b):
        v = [0] * (2 * d - 1)
        for i, x in enumerate(digits(a)):
            for j, y in enumerate(digits(b)):
                v[i + j] += x * y
        return normalize(v)

    add = [
        [normalize([x + y for x, y in zip(digits(a), digits(b))]) for b in range(q)]
        for a in range(q)
    ]
    neg = [normalize([-x for x in digits(a)]) for a in range(q)]
    mul = [[multiply(a, b) for b in range(q)] for a in range(q)]
    inv = [0] + [mul[i].index(1) for i in range(1, q)]
    return q, add, neg, mul, inv


N = 8


def verify(p, poly):
    q, add, neg, mul, inv = field(p, poly)

    class S(tuple):
        def __new__(cls, v):
            if isinstance(v, S):
                return v
            if isinstance(v, int):
                v = [v % p]
            v = tuple(v)
            return tuple.__new__(cls, v + (0,) * (N - len(v)))

        def __add__(self, x):
            return S([add[a][b] for a, b in zip(self, S(x))])

        __radd__ = __add__

        def __neg__(self):
            return S([neg[a] for a in self])

        def __sub__(self, x):
            return self + -S(x)

        def __rsub__(self, x):
            return S(x) + (-self)

        def __mul__(self, x):
            v = [0] * N
            x = S(x)
            for i, a in enumerate(self):
                if a:
                    t = mul[a]
                    for j in range(N - i):
                        v[i + j] = add[v[i + j]][t[x[j]]]
            return S(v)

        __rmul__ = __mul__

        def __truediv__(self, x):
            return self * (S(x) ** (-1))

        def __rtruediv__(self, x):
            return S(x) * (self ** (-1))

        def __pow__(self, n):
            return power(self, n)

    @cache
    def power(A, n):
        if n == 0:
            return S(1)
        if n == 1:
            return A
        if n == -1:
            assert A[0]
            v = [inv[A[0]]]
            for j in range(1, N):
                t = 0
                for k in range(j):
                    t = add[t][mul[v[k]][A[j - k]]]
                v.append(mul[v[0]][neg[t]])
            return S(v)
        if n < 0:
            return power(power(A, -1), -n)
        x = power(A, n // 2)
        return x * x * A if n % 2 else x * x

    def T(n):
        return n * (n - 1) // 2

    def sign(j):
        return 1 if j % 2 == 0 else -1

    t = S([0, 1])
    A4 = -5 * sum(j**3 * t ** (j * k) for j in range(1, N) for k in range(1, N) if j * k < N)
    A6 = -sum(
        (j**3 * (5 + 7 * j * j) // 12) * t ** (j * k)
        for j in range(1, N)
        for k in range(1, N)
        if j * k < N
    )
    lam = prod((1 - t**j) ** 3 for j in range(1, N))

    @cache
    def theta(Z):
        return sum(sign(j) * (t ** T(j)) * (Z**j) for j in range(-N, N + 1) if T(j) < N)

    @cache
    def Hb(b, Z):
        val = sum(
            sign(j) * (t ** T(-j)) * (Z ** (k - b * j))
            for j in range(N)
            if T(-j) < N
            for k in range(b * (2 * j + 1))
        )
        for h in range(-N, N + 1):
            if h == 0:
                continue
            for l in range(-N, N + 1):
                for k in range(-N, N + 1):
                    chi = int(h >= 0) - int(k < 0)
                    if not chi:
                        continue
                    r = T(l) + T(h + 1) + h * k
                    if 0 <= r < N:
                        val += chi * sign(l + h) * (t**r) * (Z ** (b * l + k))
        v = val / lam
        assert v * theta(Z) == theta(Z**b)
        if Z == S(1):
            assert v == S(b)
        return v

    def coords(Z):
        x = Z / (1 - Z) ** 2
        y = Z**2 / (1 - Z) ** 3
        for j in range(1, N):
            for k in range(1, (N - 1) // j + 1):
                x += k * t ** (j * k) * (Z**k + Z ** (-k) - 2)
                y += t ** (j * k) * (comb(k, 2) * Z**k - comb(k + 1, 2) * Z ** (-k) + k)
        assert y * y + x * y == x**3 + A4 * x + A6
        return x, y

    def det(M):
        @cache
        def step(cols):
            i = len(M) - len(cols)
            if not cols:
                return S(1)
            return sum(
                sign(j) * M[i][k] * step(cols[:j] + cols[j + 1 :]) for j, k in enumerate(cols)
            )

        return step(tuple(range(len(M))))

    @cache
    def W(v):
        u = sum(map(abs, v))
        if not u:
            return S(0)
        z = S(1)
        M = []
        for i, vi in enumerate(v):
            if not vi:
                continue
            x, y = bases[i]
            m = abs(vi)
            eps = 1 if vi > 0 else -1
            h = m * (m - 1) // 2
            Z = 2 * y + x
            z *= (
                (-1) ** h * eps ** (m * u + sum(m * abs(vj) for vj in v[i + 1 :])) * (-eps * Z) ** h
            )
            if i == 0 and vi * v[1] > 0:
                z *= (bases[1][0] - x) ** (-m * abs(v[1]))
            b = [y if eps == 1 else -x - y]
            for d in range(1, m):
                nd = {1: 3 * x * x + A4, 2: 3 * x, 3: 1}.get(d, 0)
                b.append((nd - b[-1] - sum(b[j] * b[d - j] for j in range(1, d))) / (eps * Z))

            def mono(n, d):
                return S(0) if d > n else comb(n, d) * x ** (n - d)

            for d in range(m):
                row = [S(int(d == 0))] + [
                    (
                        mono(j // 2, d)
                        if j % 2 == 0
                        else sum(b[l] * mono((j - 3) // 2, d - l) for l in range(d + 1))
                    )
                    for j in range(2, u + 1)
                ]
                M.append(row)
        return det(M) * z

    count = hits = simple = 0
    seed = next(S([a, 1]) for a in range(2, q) if all((S([a]) ** j)[0] != 1 for j in [2, 3, 4]))
    for initial in [0, 1]:
        U = seed
        V = U**2 + initial * t
        bases = coords(U), coords(V)
        W.cache_clear()
        for i, j in product(range(-2, 3), repeat=2):
            v = i, j
            D = i * i - i * j + j * j
            G = theta(U) ** (i * i - i * j) * theta(V) ** (j * j - i * j) * theta(U * V) ** (i * j)
            Z = U**i * V**j
            net = lam ** (D - 1) * U ** T(i) * V ** T(j) * theta(Z) / G
            assert net == W(v), (p, i, j, W(v), net)
            X = bases[0][0] * net**2 - W((i + 1, j)) * W((i - 1, j))
            L = net**2
            b2, b4, b6, b8 = 1, 2 * A4, 4 * A6, A6 - A4 * A4
            P3 = 3 * X**4 + b2 * X**3 * L + 3 * b4 * X**2 * L**2 + 3 * b6 * X * L**3 + b8 * L**4
            P4 = (
                2 * X**6
                + b2 * X**5 * L
                + 5 * b4 * X**4 * L**2
                + 10 * b6 * X**3 * L**3
                + 10 * b8 * X**2 * L**4
                + (b2 * b8 - b4 * b6) * X * L**5
                + (b4 * b8 - b6**2) * L**6
            )
            F = 4 * X**3 + b2 * X**2 * L + 2 * b4 * X * L**2 + b6 * L**3
            for b, c in [(1, S(1)), (3, P3), (5, F * F * P4 - P3**3)]:
                r = (
                    lam ** ((b * b - 1) * D)
                    * U ** (T(b * i) - T(i))
                    * V ** (T(b * j) - T(j))
                    * G ** (1 - b * b)
                    * Hb(b, Z)
                )
                assert c == r, (p, b, i, j, c, r)
                count += 1
                if Z == S(1):
                    hits += 1
                elif Z[0] == 1:
                    simple += 1
    print(
        q,
        "through t^",
        N - 1,
        "quotients",
        count,
        "identical Z=1",
        hits,
        "proper Z(0)=1",
        simple,
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for p, f in [(2, [1, 1, 0]), (3, [1, 0]), (5, [2, 0]), (7, [0]), (11, [0]), (13, [0])]:
        verify(p, f)
