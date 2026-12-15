"""Toy identities for pair-sampling.md, with fields of order at most 13."""
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt, prod
from sage.all import EllipticCurve, GF, crt


def binary_rows(size, bits):
    # Check joint distributions and the exact size of the missed set.
    choices = 1 << bits
    mask = (1 << size) - 1
    period = 1 << (2 * size + bits - 1)
    rows = []
    for seed in range(period):
        base, diagonals = seed & mask, seed >> size
        row = []
        for v in range(choices):
            col = base
            for j in range(bits):
                if v & (1 << j):
                    col ^= (diagonals >> j) & mask
            row.append(col)
        rows.append(row)
    for i, j in combinations(range(choices), 2):
        joint = Counter((r[i], r[j]) for r in rows)
        assert len(joint) == 1 << (2 * size)
        assert set(joint.values()) == {1 << (bits - 1)}
    tests = 0
    # A nonconstant target set can have any shape.
    for good in range(1, (1 << (mask + 1)) if size <= 3 else 70):
        z = [sum((good >> s) & 1 for s in r) for r in rows]
        num, den = choices * good.bit_count(), mask + 1
        assert sum(z) * den == period * num
        assert sum((den * t - num)**2 for t in z) == period * num * (den - good.bit_count())
        assert z.count(0) * num <= period * den
        tests += 1
    for step in (5*7, 5*13, 7*11):
        seq = [(123 + step*j) % period for j in range(period)]
        assert sorted(seq) == list(range(period))
    print(f'm={size} r={bits} seeds={period} paired_columns={choices*(choices-1)//2} target_sets={tests}')


def endpoints(p):
    F = GF(p)
    even = []
    odd = []
    irreducible = 0
    for a, b in product(F, repeat=2):
        if 4*a**3+27*b**2 == 0:
            continue
        E = EllipticCurve(F, [a, b])
        h = int(E.cardinality())
        no_root = all(x**3 + a*x + b != 0 for x in F)
        assert no_root == (h % 2 == 1)
        irreducible += int(no_root)
        count_even = 0
        for x in F:
            for y in F:
                if y**2 != x**3 + a*x + b:
                    continue
                R = E(x, y)
                assert y**2 - x**3 - a*x == b
                # The odd part of every integer <= 21 divides (3*5*7)^4
                # if it has no prime factor above 7.
                odd_mult = (3*5*7)**4
                t = odd_mult * R
                profile = [bool(t.is_zero())]
                for _ in range(6):
                    t += t
                    profile.append(bool(t.is_zero()))
                z = (tuple(map(int,(a,x,y))), tuple(profile))
                if h % 2 == 1:
                    odd.append(z)
                    assert len(set(profile)) == 1
                if R.order() % 2 == 0:
                    count_even += 1
                    if h % 2 == 0 and (h-p-1)**2 < p and pow(2,6)*odd_mult % h == 0:
                        assert not profile[0] and profile[-1]
                        even.append(z)
        assert (2*count_even >= h) if h % 2 == 0 else (count_even == 0)
    assert irreducible * 3 == p*p-1
    print(f'F_{p}: rootless={irreducible} marked_even={len(even)} odd={len(odd)}')
    return even, odd


def two_fields():
    primes = (5,7,11,13)
    charts = {p: endpoints(p) for p in primes}
    pairs = 0
    for p, q in combinations(primes,2):
        left = charts[p][0]
        right = charts[q][1]
        first = Counter(a for _, a in left)
        second = Counter(b for _, b in right)
        for a,b in product(first, second):
            assert a != b
            pairs += first[a] * second[b]
        for (t,s), (u,v) in product(left[:5], right[-5:]):
            w = [int(crt(i,j,p,q)) for i,j in zip(t,u)]
            assert tuple(z%p for z in w)==t and tuple(z%q for z in w)==u
            assert s != v
    print(f'Different identity profiles in all {pairs} paired triples from six field pairs.')


def repeated_primes():
    # No primality or independence assumptions on the final blocks.
    cases = 0
    primes=(5,7,11,13)
    for vals in product(range(1,4),repeat=4):
        big = prod(p**e for p,e in zip(primes,vals))
        for vv in product(*(range(e+1) for e in vals)):
            d = prod(p**e for p,e in zip(primes,vv))
            for subset in (primes[:2],primes[1:],primes):
                m=prod(subset)
                if sum(d%p==0 for p in subset) > 1:
                    continue
                assert (big//d) % (m//gcd(d,m)) == 0
                assert d*m <= big*max(subset)
                cases += 1
    print(f'Divisor and block-size checks with prime powers: {cases}')


if __name__ == '__main__':
    for size, bits in ((2,2),(3,3),(4,3),(5,4)):
        binary_rows(size,bits)
    two_fields()
    repeated_primes()
