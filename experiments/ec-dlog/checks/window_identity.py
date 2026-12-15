"""Exact integer tests of sections 2–5 of notes/stream-window.md.

Only fixed lattice, Laurent polynomial and carry examples. Run with Python 3.
All comparisons of slopes, half-integers and square roots use integers.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt


def tri(i):
    return i * (i - 1) // 2


def sign(i):
    return -1 if i % 2 else 1


def nonzero(row):
    # Counter's unary plus would silently discard negative coefficients.
    return {monomial: value for monomial, value in row.items() if value}


def four_boxes(b, K):
    """Independent reference from paper/tate.tex, grouped by (t-degree,Z-power)."""
    raw = Counter()
    # The first two boxes split the parity of j+u. The union is this interval.
    for j in range(isqrt(2 * K) + 1):
        degree = tri(j + 1)
        if degree <= K:
            for w in range(-b * j, b * (j + 1)):
                raw[degree, w] += sign(j)
    # Both signs of the last two boxes, before any reflection of l.
    for l in range(-isqrt(2 * K) - 1, isqrt(2 * K) + 2):
        for nu in range(1, isqrt(2 * K) + 1):
            start = tri(l) + tri(nu + 1)
            for k in range((K - start) // nu + 1):
                degree = start + nu * k
                raw[degree, b * l + k] += sign(l + nu)
                raw[degree, b * l - k - 1] -= sign(l + nu)
    return nonzero(raw), max(abs(w) for _, w in raw)


def check_power_budget(b, Y, B, K, l, k, w, degree):
    # A scalar digit x=-B maximizes |x| and T_x on [-B,B]. Take v(x)=x.
    # Split (b^2-1)T_x and x*w into powers of precomputed bases as in §5.1.
    x = -B
    J = Y * B**2
    assert K == 4 * Y**2 * B**2
    h, residue = divmod(k, Y)
    assert 0 <= residue < Y and h*h <= 49*K
    c1, c0 = divmod(b*b - 1, Y)
    powers = (c1*tri(x), c0*tri(x), x*l, x*h, x*residue)
    assert Y*powers[0] + powers[1] == (b*b - 1)*tri(x)
    assert b*powers[2] + Y*powers[3] + powers[4] == x*w
    caps = (4*J, J, 12*J, 14*J, J)
    assert all(abs(p) <= cap for p, cap in zip(powers, caps))
    # Each original base and its inverse have representatives of degree <= K.
    # Strictly positive shifts are common to both half-plane terms.
    shifts = tuple(cap + 1 for cap in caps)
    lifted = sum(p + 2*s for p, s in zip(powers, shifts))
    assert all(p + s > 0 for p, s in zip(powers, shifts))
    assert degree + K*lifted <= K*(1 + 3*(32*J + 5))


def check_cone(n, Y, B, b, counts):
    assert 0 < b < 2*Y and b % 2 == 1
    K = 4 * Y**2 * B**2
    m = (n + 1).bit_length()  # ceil(log2(n+2))
    scale = (100*K*K - 1).bit_length()
    L = 1 << scale
    R = 1 << ((2*scale + m - 1) // m)
    slopes = [R**j for j in range(m+1)]  # common denominator L
    assert slopes[-1] >= L**2
    cone, sectors = Counter(), Counter()
    max_w = 0
    # From (10) on either active sign, (2nu+1)^2 <= 8K+2 and
    # (2w-b)^2, (2k)^2 <= b^2(8K+1). Pad all bounds before the scan.
    N = isqrt(2*K+1) + 2
    k_max = isqrt(b*b*(8*K+1)) // 2 + 1
    for l in range(-2*N, 2*N+1):
        for nu in range(-N, N+1):
            start = tri(l) + tri(nu+1)
            other_l = 1 + 2*b*nu - l
            a = sign(l+nu)
            assert other_l != l and 1 + 2*b*nu - other_l == l
            assert sign(other_l+nu) == -a
            for k in range(-k_max, k_max+1):
                w, e = b*l+k, start + nu*k
                q2 = 2*w - 2*b*b*nu - b  # 2q_b
                eta2 = 2*k+1              # 2 eta
                assert q2 % 2 and eta2 % 2
                # (9) also holds off the support, for negative e, and when
                # the reflected index lies outside this finite scan.
                other_k = w - b*other_l
                assert tri(other_l) + tri(nu+1) + nu*other_k == e
                assert b*other_l + other_k == w
                old = (nu >= 0) - (k < 0)
                new = (q2 < 0) - (k < 0)
                old_ref = (nu >= 0) - (other_k < 0)
                new_ref = (q2 < 0) - (other_k < 0)
                assert a*(old-new) + sign(other_l+nu)*(old_ref-new_ref) == 0
                # Multiply (10) by 8b^2 to avoid any rounding.
                assert 8*b*b*(e-tri(nu+1)) == (2*w-b)**2 + 4*k*k - b*b - 4*q2*k
                if not new:
                    # Every positive slope gives the same half-plane value.
                    assert q2*eta2 > 0
                    if e < 0:
                        counts["negative off support"] += 1
                    continue
                assert q2*k <= 0 and e >= 0
                if e > K:
                    continue
                counts["active"] += 1
                counts["changed"] += old != new
                cone[e, w] += a*new
                max_w = max(max_w, abs(w))
                # (11), with squared or doubled bounds for integral arithmetic.
                assert max(w*w, k*k) <= 9*b*b*K
                assert l*l <= 36*K and nu*nu <= 9*K
                assert q2*q2 <= 196*b**4*K
                assert abs(q2*eta2) <= 24*b*b*K
                assert abs(q2)*L > abs(eta2) and abs(q2) < L*abs(eta2)
                check_power_budget(b, Y, B, K, l, k, w, e)

                # (12) and (13). The weak inequality is the same on both sides
                # of each shared endpoint. Exactly one signed piece survives.
                half = [-q2*L >= p*eta2 for p in slopes]
                parts = [left - right for left, right in zip(half, half[1:])]
                assert sum(parts) == new and sum(map(abs, parts)) == 1
                j = parts.index(new)
                lo, hi = slopes[j:j+2]
                assert lo*abs(eta2) <= L*abs(q2) <= hi*abs(eta2)
                assert q2*q2*L <= 24*b*b*K*hi
                assert eta2*eta2*lo <= 24*b*b*K*L
                if -q2*L in (lo*eta2, hi*eta2):
                    assert -q2*L == (lo if new == 1 else hi)*eta2
                    counts["positive tie" if new == 1 else "negative tie"] += 1
                sectors[e, w] += a*parts[j]
    counts["scanned"] += (4*N+1)*(2*N+1)*(2*k_max+1)
    expected, raw_max = four_boxes(b, K)
    assert nonzero(cone) == nonzero(sectors) == expected, (b, K)
    assert min(e for e, _ in expected) == 0
    counts["coefficients"] += len(expected)
    counts["power reduction"] += raw_max > max_w
    print(f"b={b}, K={K}: {len(expected)} coefficients, "
          f"max |w| before cancellation: four boxes {raw_max}, oriented cone {max_w}")


def ball(d, budget):
    if d == 0:
        yield ()
        return
    for v in range(-isqrt(budget), isqrt(budget)+1):
        for t in ball(d-1, budget-v*v):
            yield (v,) + t


def check_hash(a, k, beta, counts):
    carries = [t for t in ball(k-1, a) if any(t)]
    assert len(carries)+1 <= 2**(3*a)
    assert all(sum(map(abs, t)) <= a for t in carries)
    counts["short carries"] += len(carries)
    if k == 1:
        prime, theta = 1, 0
    else:
        lower = 2**(4*a) * (a+1)
        prime = lower + 1
        while any(prime % i == 0 for i in range(3, isqrt(prime)+1, 2)):
            prime += 2
        assert lower < prime < 2*lower and (k-2)*len(carries) < prime
        theta = next(z for z in range(prime)
                     if all(sum(v*z**i for i, v in enumerate(t)) % prime for t in carries))

    def coefficients(z):
        result = [0]
        for i in range(k-1):
            result.append((beta*result[-1] - z**i) % prime)
        return result

    def hash_value(c, x):
        return sum(u*v for u, v in zip(c, x)) % prime

    c, bad = coefficients(theta), coefficients(1)
    groups = defaultdict(list)
    center = (4*a+1)*beta**k
    for x in ball(k, a*((beta-1)//2)**2):
        value = center + sum(beta**j * v for j, v in enumerate(x))
        assert 0 < value and abs(value-center) < a*beta**k
        groups[value].append(x)
        counts["digits"] += 1
    radius = (beta**k - 1) // 2
    assert all(i in groups for i in range(center-radius, center+radius+1))
    for group in groups.values():
        assert len({hash_value(c, x) for x in group}) == len(group)
        if len({hash_value(bad, x) for x in group}) < len(group):
            counts["unsafe theta"] += 1
        for x, y in combinations(group, 2):
            diff = [u-v for u, v in zip(x, y)]
            t = [0]
            for v in diff:
                quotient, rem = divmod(v+t[-1], beta)
                assert rem == 0
                t.append(quotient)
            assert t[-1] == 0 and any(t)
            norm = sum(v*v for v in t)
            assert norm <= a
            assert (beta-1)**2 * norm <= sum(v*v for v in diff) <= a*(beta-1)**2
            h = (hash_value(c, x) - hash_value(c, y)) % prime
            assert h == sum(v*theta**i for i, v in enumerate(t[1:-1])) % prime != 0
            counts["same integer pairs"] += 1
    print(f"a={a}, k={k}, beta={beta}: L_H={prime}, theta={theta}, "
          f"{len(groups)} values, max multiplicity {max(map(len, groups.values()))}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked")
    totals = Counter()
    for n, Y, B, multipliers in (
        (16, 3, 1, (1, 3, 5)),
        (130, 5, 1, (7, 9)),
        (96, 3, 3, (1, 3)),
    ):
        for b in multipliers:
            check_cone(n, Y, B, b, totals)
    for a, k, beta in ((3, 1, 3), (4, 4, 3), (5, 3, 5), (6, 5, 5), (6, 6, 3)):
        check_hash(a, k, beta, totals)
    for key in ("changed", "negative off support", "positive tie", "negative tie",
                "power reduction", "same integer pairs", "unsafe theta"):
        assert totals[key] > 0, key
    print("PASS:", ", ".join(f"{k}={v}" for k, v in sorted(totals.items())))


if __name__ == "__main__":
    main()
