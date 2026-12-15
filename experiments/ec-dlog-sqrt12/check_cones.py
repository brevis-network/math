#!/usr/bin/env python3
"""Finite tests for the signed Tate cone and the slope partition.

Run with Python 3.10+ and the standard library. No project imports.
An integer Laurent-series division gives the independent reference.
Finite tests are a check on formulas and endpoints, not an asymptotic proof.
"""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def tri(l):
    return l * (l - 1) // 2


def sign(i):
    return 1 - 2 * (i % 2)


def angles(K):
    r = isqrt(2 * K) + 2
    return [l for l in range(-r, r + 1) if tri(l) <= K]


def differences(B, g, K, nu, k):
    # No floating-point slope comparisons. The sign of 2*k+1 is preserved.
    h = [int(nu >= 0)]
    h.extend(int(8 * K * nu >= B ** (2 * j) * (2 * k + 1)) for j in range(g + 1))
    h.append(int(k < 0))
    return tuple(x - y for x, y in zip(h, h[1:]))


def check_location(B, g, K, nu, k, hits):
    ds = differences(B, g, K, nu, k)
    chi = int(nu >= 0) - int(k < 0)
    ctx = (B, g, K, nu, k, ds)
    require(sum(ds) == chi and sum(map(abs, ds)) == abs(chi), "telescoping", ctx)
    require(all(e >= 0 if k >= 0 else e <= 0 for e in ds), "direction", ctx)
    if not chi:
        return
    E = tri(nu + 1) + nu * k
    require(2 * E >= abs(nu * (2 * k + 1)), "energy", ctx)
    if E > K:
        return
    part = ds.index(chi)
    hits[part, chi] += 1
    require((part == 0) == (nu == 0), "zero slice", ctx)
    if part == 0:
        require(k >= 0, "first", ctx)
    elif part <= g:
        j = part - 1
        t = 8 * K * abs(nu)
        lo = B ** (2 * j) * abs(2 * k + 1)
        hi = B ** (2 * j + 2) * abs(2 * k + 1)
        require(lo <= t <= hi, "slope", ctx)
        require(2 * abs(nu) <= B ** (j + 1), "middle nu", ctx)
        require((abs(k) - 1) * B**j <= 2 * K, "middle k", ctx)
    else:
        require((abs(k) - 1) * B**g <= 2 * K and nu**2 <= 2 * K, "last", ctx)


def slope_checks(B, g, K):
    Y = B**g
    require(K >= 4 * Y * Y, "input", B, g, K)
    hits = Counter()
    # Every contributing pair with nu != 0 and energy <= K, both signs.
    for n in range(1, isqrt(2 * K) + 2):
        cap = (K - tri(n + 1)) // n
        for k in range(cap + 2):  # include the first point past the cutoff
            check_location(B, g, K, n, k, hits)
            check_location(B, g, K, -n, -k - 1, hits)
    # The geometric boundary is infinite. Include all required unpaired
    # indices and long examples, plus inactive quadrants near every wall.
    for k in list(range(-2, 4 * K + 2)) + [-K * K, K * K]:
        check_location(B, g, K, 0, k, hits)
    for n in (-K, -isqrt(2 * K), -2, -1, 0, 1, 2, isqrt(2 * K), K):
        for j in range(g + 1):
            wall = (8 * K * n - B ** (2 * j)) // (2 * B ** (2 * j))
            for k in range(wall - 2, wall + 3):
                check_location(B, g, K, n, k, hits)
    # Independent exhaustive rectangle on the small boundary examples.
    if K <= 110:
        for n, k in product(range(-K - 1, K + 2), range(-K - 1, K + 2)):
            check_location(B, g, K, n, k, hits)
    require(hits[0, 1] > 0 and hits[0, -1] == 0, "empty first", B, g, K)
    for j in range(1, g + 2):
        require(hits[j, 1] > 0 and hits[j, -1] > 0, "empty slice", j, hits)
    return sum(hits.values())


def reflections(K, b):
    require(0 <= b <= isqrt(K), "reflection parameter", b, K)
    count = 0
    for l in angles(K):
        L = 2 * l - 1
        require(L % 2 == 1 and (L + 1) // 2 == l and L * L <= 25 * K, "angle", K, l)
        end = max(0, -b * L)
        # Enumerate every unpaired index and sample both sides of the wall.
        for k in [*range(end + 3), 4 * K, K * K]:
            w = b * l + k
            lp, kp = (1 - L) // 2, k + b * L
            require(lp == 1 - l and b * lp + kp == w, "Laurent index", b, l, k)
            require(tri(l) == tri(lp) and sign(l) == -sign(lp), "reflection sign", b, l, k)
            require(1 - lp == l and kp + b * (2 * lp - 1) == k, "involution", b, l, k)
            require((kp < 0) == (l <= 0 and k < b * (1 - 2 * l)), "unpaired", b, l, k)
            if kp < 0:
                require(abs(w) <= 4 * K, "w bound", b, K, l, k)
            count += 1
    return count


def parity_checks(A, eps, g):
    B = A * A + eps * A + 1
    u = -A if eps else A
    coeff = [c for j in range(g) for c in (B**j, u * B**j)] + [B**g]
    require(coeff[0] == 1 and B % 2 == 1, "radix", B)
    rng = Random(1729 + B + g)
    count = 0
    for _ in range(1000):
        rest = [rng.randint(-2 * B, 2 * B) for _ in coeff[1:]]
        M = sum((c % 2) * x for c, x in zip(coeff[1:], rest))
        P = sum(c * x for c, x in zip(coeff[1:], rest))
        for v in (-B, -2, -1, 0, 1, 2, B):
            L = v + P
            require((L % 2 == 1) == ((v + M - 1) % 2 == 0), "parity", B, v, rest)
            if L % 2 == 0:
                continue
            j = (v + M - 1) // 2
            a = [1 + 2 * j - M, *rest]
            # With all other L-digits negated, the new parity coordinate is -1-j.
            b = [1 + 2 * (-1 - j) + M, *[-x for x in rest]]
            require(a[0] == v and b == [-x for x in a], "reflected digits", a, b)
            require(sum(x * y for x, y in zip(coeff, b)) == -L, "reflected L", a, b)

            def radii(z):
                return [x * x + eps * x * y + y * y for x, y in zip(z[:-1:2], z[1:-1:2])] + [
                    z[-1] ** 2
                ]

            require(radii(a) == radii(b), "shell or top changed", a, b)
            count += 1
    return count


def add_scaled(out, row, shift, multiplier):
    for j, value in row.items():
        j += shift
        s = out.get(j, 0) + multiplier * value
        if s:
            out[j] = s
        else:
            out.pop(j, None)


def theta(K, b):
    rows = [{} for _ in range(K + 1)]
    for l in angles(K):
        add_scaled(rows[tri(l)], {0: sign(l)}, b * l, 1)
    return rows


def divide_one_minus_Z(row):
    """Exact Laurent division by 1-Z, including negative exponents."""
    if not row:
        return {}
    r = {}
    carry = 0
    for j in range(min(row), max(row) + 1):
        carry += row.get(j, 0)
        if carry:
            r[j] = carry
    require(carry == 0, "nonzero remainder at Z=1", row)
    return r


def direct(K, b):
    # First solve Theta(Z) H = Theta(Z^b) one t-degree at a time.
    den = [(r, d) for r, d in enumerate(theta(K, 1)) if r and d]
    H = []
    for n, row in enumerate(theta(K, b)):
        for r, poly in den:
            if r > n:
                break
            for j, coeff in poly.items():
                add_scaled(row, H[n - r], j, -coeff)
        H.append(divide_one_minus_Z(row))
        require(sum(H[n].values()) == (b if n == 0 else 0), "H_b(1)", b, n)
    # Independently multiply by the defining infinite product for Lambda.
    lam = [1] + [0] * K
    for r in range(1, K + 1):
        for _ in range(3):
            for j in range(K, r - 1, -1):
                lam[j] -= lam[j - r]
    out = [{} for _ in H]
    for r, c in enumerate(lam):
        if c:
            for n in range(K - r + 1):
                add_scaled(out[n + r], H[n], 0, c)
    return out


def by_cones(B, g, K, b, cutoff):
    require(0 <= cutoff <= K, "cutoff", cutoff, K)
    out = [{} for _ in range(cutoff + 1)]
    for l in angles(cutoff):
        n = tri(l)
        if l <= 0:
            for k in range(b * (1 - 2 * l)):
                require(differences(B, g, K, 0, k)[0] == 1, "first support")
                add_scaled(out[n], {b * l + k: sign(l)}, 0, 1)
        # Use different loops for the positive and negative geometric tails.
        for nu in range(-isqrt(2 * (cutoff - n)) - 1, isqrt(2 * (cutoff - n)) + 2):
            if not nu:
                continue
            m = n + tri(nu + 1)
            max_k = (cutoff - m) // abs(nu)
            ks = range(0, max_k + 1) if nu > 0 else range(-max_k, 0)
            for k in ks:
                ds = differences(B, g, K, nu, k)
                require(ds[0] == 0, "nonzero nu in first", l, nu, k)
                for e in ds[1:]:
                    if e:
                        add_scaled(out[m + nu * k], {b * l + k: sign(l + nu) * e}, 0, 1)
    return out


def main():
    tests = [
        (5, 1, 100),
        (5, 1, 101),
        (5, 2, 2500),
        (5, 2, 2513),
        (13, 1, 676),
        (17, 1, 1156),
        (3, 3, 2916),
    ]
    for B, g, K in tests:
        hits = slope_checks(B, g, K)
        print(f"slopes B={B} g={g} K={K} active probes={hits}")
    # Equality cannot occur at odd B. Stress the endpoint convention
    # separately with an even test radix and a slope wall in both signs.
    require(differences(2, 2, 66, 1, 16) == (0, 0, 0, 1), "positive tie")
    require(differences(2, 2, 66, -1, -17) == (0, 0, -1, 0), "negative tie")
    print("extra signed ties passed")
    count = sum(
        reflections(K, b)
        for K in (100, 676, 2500)
        for b in (0, 1, 2, 3, 4, 5, 6, 9, 15, 21, 25, 49)
        if b * b <= K
    )
    print("first-slice reflections", count)
    print(
        "odd-L substitutions",
        sum(parity_checks(*p) for p in [(2, 0, 1), (2, 0, 3), (4, 0, 2), (3, 1, 1), (3, 1, 3)]),
    )
    for B, g, K, cutoff, bs in [
        (5, 1, 100, 100, (0, 1, 2, 3, 4, 5, 9)),
        (13, 1, 676, 676, (9,)),
        (5, 2, 2500, 100, (0, 1, 6, 15, 21, 25)),
    ]:
        for b in bs:
            ref = direct(cutoff, b)
            got = by_cones(B, g, K, b, cutoff)
            for degree, (a, c) in enumerate(zip(ref, got)):
                require(a == c, "coefficient mismatch", B, g, K, b, degree)
        print(f"integer Laurent equality B={B} g={g} K={K} through t^{cutoff}, b={bs}")
    print("PASS")


if __name__ == "__main__":
    main()
