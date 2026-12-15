"""Exact finite checks for the signed cone expansion and ordinary interpolation.

Run with python3. All examples are fixed. T(j) = j(j-1)/2.
The cone is a finite sum after imposing the quadratic cutoff. The separate
half-space sums need not be polynomials. We retain their negative t-powers
when evaluating them at nonzero field elements.
"""

from collections import Counter
from math import isqrt


def tri(j):
    return j * (j - 1) // 2


def sign(j):
    return 1 - 2 * (j & 1)


def nonzero(counts):
    # Unary "+" on a Counter would discard negative coefficients too.
    return {key: value for key, value in counts.items() if value}


def four_boxes(b, K):
    """Original Laurent expansion of Lambda(t) Theta(Z^b,t)/Theta(Z,t)."""
    result = Counter()
    for j in range(isqrt(2 * K) + 1):
        degree = tri(j + 1)
        if degree <= K:
            for u in range(-j, j + 1):
                for r in range(b):
                    result[degree, b * u + r] += sign(j)
    for l in range(-isqrt(2 * K) - 1, isqrt(2 * K) + 2):
        for n in range(1, isqrt(2 * K) + 1):
            degree = tri(l) + tri(n + 1)
            for k in range((K - degree) // n + 1):
                q = degree + n * k
                result[q, b * l + k] += sign(l + n)
                result[q, b * l - k - 1] -= sign(l + n)
    return nonzero(result)


def points(b, K, bound):
    """Enumerate the common quadratic ball, without imposing either sign."""
    m = isqrt(2 * (bound // K)) + 1
    for l in range(-m, m + 1):
        tl = tri(l)
        if K * tl > bound:
            continue
        nmax = isqrt(bound // K - tl)
        for n in range(-nmax, nmax + 1):
            cost = K * (tl + n * n)
            wmax = isqrt(bound - cost)
            a = sign(l + n)
            base = tl + tri(n + 1)
            for w in range(-wmax, wmax + 1):
                k = w - b * l
                yield cost + w * w, base + n * k, w, a, n, k


def check_single():
    samples = total = negative = 0
    for b in (1, 2, 3, 5, 7):
        for K in (b * b, b * b + 1, 2 * b * b):
            cone = Counter()
            for _, q, w, a, n, k in points(b, K, 12 * K * K):
                total += 1
                if q > K:
                    continue
                if n >= 0:
                    cone[q, w] += a
                if k < 0:
                    cone[q, w] -= a
                if q < 0 and n >= 0:
                    negative += 1
            assert nonzero(cone) == four_boxes(b, K), (b, K)
            samples += 1
    assert negative > 0
    print(f"Single cone: {samples} cases, {total:,} points, "
          f"{negative:,} negative-degree terms in the first half-space")


def grouped_cone(b, K, bound):
    """Group by exact radius, t-degree and Z-degree, including negative terms."""
    rows = Counter()
    for radius, q, w, a, n, k in points(b, K, bound):
        if n >= 0:
            rows[radius, q, w] += a
        if k < 0:
            rows[radius, q, w] -= a
    rows = nonzero(rows)
    # Only after cancellation within a shell are the remaining powers nonnegative.
    assert all(q >= 0 for _, q, _ in rows)
    return [(r, q, w, a) for (r, q, w), a in rows.items() if q <= K]


def product_sum(factors, K, bound):
    # Independent Laurent variables make the check sensitive to each factor.
    terms = {(0, 0, ()): 1}
    for factor in factors:
        nxt = Counter()
        for (s, e, indices), coeff in terms.items():
            for r, q, w, a in factor:
                if s + r <= bound and e + q <= K:
                    nxt[s + r, e + q, indices + (w,)] += coeff * a
        terms = nonzero(nxt)
    result = Counter()
    for (_, q, indices), value in terms.items():
        result[q, indices] += value
    return nonzero(result)


def check_joint():
    # Two quotients and one ordinary theta. The latter pays K*T(l), not T(l).
    K = 9
    bound = 12 * 3 * K * K
    cone = [grouped_cone(b, K, bound) for b in (2, 3)]
    cone.append([(K * tri(l), tri(l), l, sign(l)) for l in range(-K, K + 2)
                 if K * tri(l) <= bound])
    original = [[(0, q, w, a) for (q, w), a in four_boxes(b, K).items()]
                for b in (2, 3)]
    original.append([(0, tri(l), l, sign(l)) for l in range(-K, K + 2)])
    expected = product_sum(original, K, 0)
    assert product_sum(cone, K, bound) == expected
    # An artificially small *joint* bound loses terms even when every factor
    # is separately allowed its exact share of that bound.
    small = K * K
    joint = product_sum(cone, K, small)
    separate = product_sum([[row for row in f if row[0] <= small] for f in cone],
                           K, 3 * small)
    assert joint != separate and joint != expected
    print(f"Joint ball: 2 quotients and 1 theta, {len(expected):,} Laurent "
          f"coefficients through order {K}, tight-cutoff control passed")


def mul(x, y, limit=None):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i + j] += a * b
    return out if limit is None else out[:limit + 1]


def power(x, exponent, limit=None):
    out = [1]
    for _ in range(exponent):
        out = mul(out, x, limit)
    return out


def inverse(x, K):
    assert x[0] == 1
    out = [1]
    for i in range(1, K + 1):
        out.append(-sum(x[j] * out[i - j] for j in range(1, min(i+1, len(x)))))
    return out


def jacobi_target(z, b, K):
    """Independent product formula, after cancelling (1-Z^b)/(1-Z)."""
    iz = inverse(z, K)
    result = [0] * (K + 1)
    for i in range(b):
        for j, v in enumerate(power(z, i, K)):
            result[j] += v
    for j in range(1, K + 1):
        def one_minus_tj(f):
            return [1] + [0] * (j - 1) + [-c for c in f]
        for f in ([1], [1], [1], power(z, b, K), power(iz, b, K)):
            result = mul(result, one_minus_tj(f), K)
        for f in (z, iz):
            result = mul(result, inverse(one_minus_tj(f), K), K)
    return result


def evaluate(poly, x, ell):
    value = 0
    for v in reversed(poly):
        value = (value * x + v) % ell
    return value


def interpolate(samples, ell):
    # Newton interpolation. The current basis vanishes at all earlier nodes.
    basis = [1]
    out = [0] * len(samples)
    for x, y in samples:
        c = (y - evaluate(out, x, ell)) * pow(evaluate(basis, x, ell), -1, ell)
        for j, v in enumerate(basis):
            out[j] = (out[j] + c * v) % ell
        basis = [v % ell for v in mul(basis, [-x, 1])]
    return out


def check_interpolation():
    K, b, ell = 4, 2, 503
    bound = 12 * K * K
    shift = isqrt(bound)
    z = [1, 1, -2, 1, -1]  # (1-t)(1+2t+t^3), in particular Z(0)=1
    iz = inverse(z, K)
    first, second = [], []
    surviving = Counter()
    for _, q, w, a, n, k in points(b, K, bound):
        if n >= 0:
            first.append((q, w + shift, a))
        if k < 0:
            second.append((q, w + shift, a))
        if (n >= 0) != (k < 0):
            assert q >= 0
            surviving[q, w + shift] += a if n >= 0 else -a

    # Direct ordinary polynomial multiplication with no intermediate truncation.
    degree = max(q + i * (len(z) - 1) for q, i in surviving) + shift * K
    direct = [0] * (degree + 1 - shift * K)
    zp = [power(z, i) for i in range(2 * shift + 1)]
    for (q, i), a in surviving.items():
        for j, v in enumerate(zp[i]):
            direct[q + j] += a * v
    direct = mul(direct, power(iz, shift))
    assert direct[:K + 1] == jacobi_target(z, b, K)

    # Evaluate each half-space at the SAME nonzero field elements, preserving
    # every negative t-power. Only their difference is interpolated.
    powers = {q for q, _, _ in first + second}
    assert min(powers) < 0
    samples = []
    skipped = 0
    for t in range(1, ell):
        u, v = evaluate(z, t, ell), evaluate(iz, t, ell)
        if not u or not v:
            skipped += 1
            continue
        tp = {q: pow(t, q, ell) for q in powers}
        up = [pow(u, i, ell) for i in range(2 * shift + 1)]
        left = sum(a * tp[q] * up[i] for q, i, a in first)
        right = sum(a * tp[q] * up[i] for q, i, a in second)
        samples.append((t, (left - right) * pow(v, shift, ell) % ell))
        if len(samples) == degree + 5:
            break
    assert skipped and len(samples) == degree + 5
    recovered = interpolate(samples[:degree + 1], ell)
    assert recovered == [v % ell for v in direct]
    assert all(evaluate(recovered, t, ell) == y for t, y in samples[degree + 1:])
    print(f"Ordinary interpolation mod {ell}: degree bound {degree}, "
          f"minimum signed exponent {min(powers)}, {len(samples):,} good nodes "
          f"including 4 held out, {skipped} root(s) skipped")
    print("Jacobi coefficients through order", K, direct[:K + 1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked")
    check_single()
    check_joint()
    check_interpolation()
