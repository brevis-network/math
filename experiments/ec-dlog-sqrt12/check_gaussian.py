#!/usr/bin/env python3
"""Independent finite checks for Sections 8, 9 and Appendix A.

This checks signs, factors and cancellation on small sums at high precision.
It does not certify analytic truncation estimates or the asymptotic complexity.
The comparisons use mpmath, without any numerical routines from the algorithm.
"""

from functools import lru_cache
from itertools import product
from mpmath import mp

mp.dps = 155
Z = range(-18, 19)


def phase(x):
    return mp.expjpi(2 * x)


def gaussian(x):
    return mp.exp(-mp.pi * x)


def close(a, b, name):
    if not abs(a - b) < mp.mpf("1e-65"):
        raise ArithmeticError(f"{name} failed with residual {mp.nstr(abs(a - b), 7)}")


def doubling():
    F, G = mp.mpf(4) / 3, mp.mpf(13) / 17
    for c, xi in [(F / 2, 1 / (2 * F)), (F / 3, -mp.mpf(4) / 9)]:
        translates = (0, c)

        @lru_cache(None)
        def table(t, h, a):
            xs = [F * z + translates[h] + a * F / 2 for z in Z]
            d = min(G * x * x for x in xs)
            weights = [gaussian(t * (G * x * x - d)) for x in xs]
            real = mp.fsum(weights)
            star = mp.fsum(w * phase(xi * x) for w, x in zip(weights, xs))
            return d, real, star

        for t, h, a in product([1, 2, 4], range(2), range(2)):
            d, M, U = table(t, h, a)
            left, right = mp.zero, mp.mpc(0)
            for b in range(2):
                d1, m1, u1 = table(2 * t, h, a ^ b)
                d2, m2, u2 = table(2 * t, 0, b)
                w = gaussian(2 * t * (d1 + d2 - d))
                left += w * m1 * m2
                right += w * u1 * u2
            close(left, M * M, "real doubling")
            close(right, M * U, "complex doubling")
        if c == F / 2:
            close(table(1, 1, 0)[2], 0, "tied nearest points with exact phase cancellation")
    print("PASS  24 half-translate pairs, with a tie and a vanishing complex sum")


def gram():
    A, a = mp.mpf(5) / 7, mp.mpf(1) / 3
    C, L, c = mp.mpf(2) / 9, -mp.mpf(3) / 10, mp.mpf(1) / 8
    Q = lambda z: C * z * z + L * z + c
    child = [
        mp.fsum(gaussian(A * (2 * z + e - a) ** 2) * phase(Q(2 * z + e)) for z in Z) for e in (0, 1)
    ]
    B, D = 2 * A, 4 * C
    mixed = {}
    for e, h in product(range(2), repeat=2):
        ap, bp = (a - e) / 2 + (a - h) / 2, (a - e) / 2 - (a - h) / 2
        be, bh = 4 * C * e + 2 * L, 4 * C * h + 2 * L
        out = mp.mpc(0)
        for rho in range(2):
            f, g = (be - bh + rho) / 2, (be + bh - rho) / 2
            # u is integral. k is the Fourier dual of the second variable.
            for u, k in product(Z, repeat=2):
                nu = k - D * u - g
                out += gaussian(B * (u - ap) ** 2 + nu**2 / B) * phase(
                    Q(e) - Q(h) + f * u - bp * nu
                )
        entry = out / (2 * mp.sqrt(B))
        mixed[e, h] = entry
        close(entry, child[e] * mp.conj(child[h]), "Gram after Poisson")
    best = max(range(2), key=lambda e: mp.re(mixed[e, e]))
    parent = mp.fsum(gaussian(A * (z - a) ** 2) * phase(Q(z)) for z in Z)
    close(parent, (mixed[0, best] + mixed[1, best]) / mp.conj(child[best]), "parent")
    print("PASS  Four Gram entries and reconstruction from a single column")


def reciprocals():
    for P in (3, 4, 7, 29):
        for r in range(-15, 16, 2):
            value = mp.one / P / (phase(mp.mpf(r) / (2 * P)) - 1)
            geometric = -mp.fsum(phase(mp.mpf(r) * k / (2 * P)) for k in range(P)) / (2 * P)
            close(value, geometric, "reciprocal")
    print("PASS  64 odd-frequency reciprocal identities of both signs")


def filters():
    ell, rho = 7, 3
    P = lambda z: z * (z - 1) // 2 - 2 * z + 3
    seq = [pow(rho, j, ell) for j in range(ell - 1)]
    t1, t2 = [2, 3, 4], [3, 4]
    periods = 8 * 2 * len(t1), 8 * 2 * len(t2)
    damping = 34

    def synthesize(table, N, r):
        coeffs = [
            mp.fsum(
                a * mp.exp(mp.pi * damping * j / len(table)) * phase(-mp.mpf(b) * j / N)
                for j, a in enumerate(table)
            )
            / N
            for b in range(N)
        ]
        return [
            mp.fsum(coeffs[b] * phase(mp.mpf(b) * j / N) for b in range(N))
            * gaussian(mp.mpf(damping) * j / r)
            for j in range(N)
        ]

    first, second = (synthesize(ts, N, len(ts)) for ts, N in zip([t1, t2], periods))

    def lookup(j, data, length):
        b, r = divmod(j, len(data))
        return data[r] * gaussian(mp.mpf(damping) * b * len(data) / length)

    interval = range(-97, 98)
    direct, extra, numerical = 0, 0, mp.mpc(0)
    for z in interval:
        u, v = z * z, (z - 1) ** 2
        if u < len(t1) and v < len(t2):
            direct += seq[P(z) % (ell - 1)] * t1[u] * t2[v]
        elif u % periods[0] < len(t1) and v % periods[1] < len(t2):
            extra += 1
        numerical += seq[P(z) % (ell - 1)] * lookup(u, first, len(t1)) * lookup(v, second, len(t2))
    if (direct, extra) != (75, 20):
        raise ArithmeticError(f"alias count {extra}, exact sum {direct}")
    close(numerical, direct, "two filters")
    print("PASS  Two simultaneous damped filters, 20 aliases, rounded result 75")


if __name__ == "__main__":
    doubling()
    gram()
    reciprocals()
    filters()
