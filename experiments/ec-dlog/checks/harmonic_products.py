"""Fixed integer certificates for the independent harmonic-products note.

The supports are explicit, with positive multiplicities. The vanishing
of the low moments and coefficients is checked using integer arithmetic.
This file uses only the standard library. No fields or curves are inputs.
"""

from collections import Counter
from math import gcd

# m copies of the orbit of a+ib under the quarter rotations and conjugation.
# Duplicates *within* each orbit are removed before applying its multiplicity.
# These are finite certificates. No minimality is asserted.
SUPPORTS = {
    8: [(1, 0, 4), (1, 1, 1)],
    16: [(1, 0, 6), (1, 1, 12), (2, 0, 43), (2, 1, 22), (2, 2, 28),
         (3, 2, 42), (4, 0, 1), (4, 1, 27), (5, 0, 4)],
    20: [(1, 0, 195), (1, 1, 78), (2, 0, 48), (2, 1, 3), (2, 2, 402),
         (3, 0, 247), (3, 1, 209), (3, 2, 32), (4, 0, 4)],
}
FIRST = {8: -20, 16: -139154028000, 20: -6026574528000}


def orbit(a, b):
    return {(eps*x, sig*y) for x, y in ((a, b), (b, a))
            for eps in (1, -1) for sig in (1, -1)}


def checked_polynomial(n):
    factors = Counter()
    moments = [[0, 0] for _ in range(n)]
    for a, b, m in SUPPORTS[n]:
        for x, y in orbit(a, b):
            assert m > 0 and 0 < x*x+y*y <= 25
            factors[2*x, x*x+y*y] += m
            u, v = 1, 0
            for k in range(n):
                u, v = x*u-y*v, y*u+x*v
                moments[k][0] += m*u
                moments[k][1] += m*v
    assert not any(x or y for x, y in moments[:-1])
    r, s = moments[-1]
    assert r and not s

    # Check the actual polynomial product independently of Newton's formulas.
    coef = [1]+[0]*n
    for (a, b), count in factors.items():
        for _ in range(count):
            for i in range(n, 1, -1):
                coef[i] += a*coef[i-1]+b*coef[i-2]
            coef[1] += a
    assert coef == [1]+[0]*(n-1)+[FIRST[n]] and n*coef[n] == -2*r
    return factors


def test_lift(n):
    factors = checked_polynomial(n)
    m = 16*n
    precision = n//4 * m
    modulus = 3**precision
    target = (pow(17, m*n, modulus)+3**(precision-2)) % modulus
    assert gcd(target, 3) == 1
    t, unit = 0, FIRST[n]
    while unit % 3 == 0:
        t, unit = t+1, unit//3
    h0 = m//(3*n)
    delta = m//(8*n)
    assert h0 >= t+1 and delta > 0

    def value(h, y, mod, check=False):
        z = y * 3**h
        product = 1
        for (a, b), count in factors.items():
            f = 1+a*z+b*z*z
            if check:
                assert 1 <= f <= 3**m and gcd(f, 6) == 1
            product = product * pow(f, count, mod) % mod
        return product

    # Pre-place one block at each height, adjust the first small factor,
    # then replace the blocks individually without negative exponents.
    heights = [h for h in range(h0, m//4, delta) if t+n*h+1 < precision]
    p = 1
    for h in heights:
        p = p*value(h, 2, modulus) % modulus
    low_mod = 3**(t+n*h0+1)
    small = (target * pow(p, -1, low_mod)) % low_mod
    if small % 2 == 0:
        small += low_mod
    assert 0 < small < 3**m and gcd(small, 6) == 1
    p = small * p % modulus
    start = small
    output = []
    for h in heights:
        j = t+n*h
        end = min(j+n*delta+1, precision)
        assert (p-target) % 3**(j+1) == 0
        fixed = p * pow(value(h, 2, modulus), -1, modulus) % modulus
        y = 2
        for digit in range(1, end-j):
            mod = 3**(j+digit+1)
            solutions = [u for u in (y, y+3**digit, y+2*3**digit)
                         if (fixed*value(h, u, mod)-target) % mod == 0]
            assert len(solutions) == 1
            y = solutions[0]
        if y % 2:
            y += 3**(end-j)
        assert y > 0 and y % 2 == 0 and y % 3 == 2
        p = fixed * value(h, y, modulus, check=True) % modulus
        assert (p-target) % 3**end == 0
        output.append((h, y))
    assert p == target
    for h, y in reversed(output):
        start = (start*value(h, y, modulus)) % modulus
    assert start == target
    print(f"N={n}, total orbit size={sum(factors.values())}, coefficient={FIRST[n]}, "
          f"valuation={t}, precision={precision}, corrected blocks={len(output)}")


if __name__ == "__main__":
    for degree in SUPPORTS:
        test_lift(degree)
    print("PASS: integer harmonic moments, factor sizes and complete ternary lifts")
