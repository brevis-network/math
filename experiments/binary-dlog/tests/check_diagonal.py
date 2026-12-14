"""Exact composite-ring tests for the diagonal shifts in the deterministic algorithm.

Run python3 -BS -Werror tests/check_diagonal.py from the project root.
The matrices here are synthetic. Bareiss determinants are evaluated over Z.
"""

from itertools import product
from math import gcd
from random import Random

from check_detshort import add, det, eye, minor, mul, tr, zero


def shift(x, modulus):
    """Choose two on the support of x+1 and one on the complement."""
    h = gcd(pow(x + 1, modulus.bit_length(), modulus), modulus)
    other = modulus // h
    d = (1 + other * pow(other, -1, h)) % modulus
    assert gcd(d * (x + d), modulus) == 1
    assert (d - 1) * (d - 2) % modulus == 0
    return d


def diagonal(values):
    return [[x if i == j else 0 for j in range(len(values))] for i, x in enumerate(values)]


def reduce_mod(a, modulus):
    return [[v % modulus for v in row] for row in a]


def invert(a, modulus):
    """Gauss-Jordan on matrices promised to have unit leading minors."""
    n = len(a)
    buf = [r + s for r, s in zip(a, eye(n), strict=True)]
    for i, row in enumerate(buf):
        scale = pow(row[i], -1, modulus)
        u = buf[i] = [(x * scale) % modulus for x in row]
        for j, other in enumerate(buf):
            if j != i:
                buf[j] = [(x - other[i] * y) % modulus for x, y in zip(other, u, strict=True)]
    result = [r[n:] for r in buf]
    assert reduce_mod(mul(a, result), modulus) == eye(n)
    return result


def complete(a, modulus):
    """Divide and conquer on a diagonal, using the Schur complement."""
    if len(a) == 1:
        return [shift(a[0][0], modulus)]
    k = len(a) // 2
    left = range(k)
    right = range(k, len(a))
    northwest = minor(a, left, left)
    d = complete(northwest, modulus)
    inv = invert(add(northwest, diagonal(d)), modulus)
    correction = mul(mul(minor(a, right, left), inv), minor(a, left, right))
    schur = reduce_mod(add(minor(a, right, right), correction, -1), modulus)
    return d + complete(schur, modulus)


def check_leading(a, modulus, step):
    count = 0
    for j in range(step, len(a) + 1, step):
        assert gcd(det(minor(a, range(j), range(j))), modulus) == 1
        count += 1
    return count


def offset(a, modulus, b):
    """Lower bidiagonal row operation with diagonal off-blocks."""
    n = len(a)
    op = eye(n)
    eta = eye(b)
    stack = [r[:] for r in eta]
    for k in range(b, n, b):
        inv = invert(minor(a, range(k), range(k)), modulus)
        h = mul(minor(a, range(k, k + b), range(k)), inv)
        test = reduce_mod(mul(mul(h, stack), invert(eta, modulus)), modulus)
        d = complete(test, modulus)
        check_leading(add(test, diagonal(d)), modulus, 1)
        for j, value in enumerate(d):
            op[k+j][k-b+j] = value
        eta = reduce_mod(mul(diagonal([-x for x in d]), eta), modulus)
        stack.extend(eta)
    return reduce_mod(mul(op, a), modulus)


def interleave(a, b):
    n = len(a)
    sym = zero(2*n, 2*n)
    for i, row in enumerate(a):
        for j, val in enumerate(row):
            sym[i][n+j] = sym[n+j][i] = val
    assert tr(sym) == sym
    order = [i+j+s for i in range(0, n, b) for s in (0, n) for j in range(b)]
    return minor(sym, order, order)


def main():
    assert __debug__
    assert gcd(9, 15) == 3 and gcd(10, 15) == 5 and shift(8, 15) == 11
    scalars = mixed = matrices = 0
    for modulus in range(3, 402, 2):
        for x in range(modulus):
            scalars += 1
            mixed += shift(x, modulus) not in (1, 2)
    for modulus in (3, 5, 9, 15):
        for x, y, z, w in product(range(modulus), repeat=4):
            a = [[x, y], [z, w]]
            d = complete(a, modulus)
            check_leading(add(a, diagonal(d)), modulus, 1)
            matrices += 1
    rng = Random(14122026)
    offset_minors = chains = prefixes = 0
    for modulus in (3, 9, 15, 27, 45, 105, 225, 1155, 3**5 * 5**3 * 7):
        for b, blocks in product((1, 2, 3, 4), (2, 3, 5)):
            n = b * blocks
            units = [u for u in range(1, min(modulus, 200)) if gcd(u, modulus) == 1]
            for _ in range(2):
                lower, upper = eye(n), eye(n)
                for i in range(n):
                    upper[i][i] = rng.choice(units)
                    for j in range(i):
                        lower[i][j] = rng.randrange(modulus)
                        upper[j][i] = rng.randrange(modulus)
                a = reduce_mod(mul(lower, upper), modulus)
                shifted = offset(a, modulus, b)
                check_leading(shifted, modulus, b)
                whole = interleave(shifted, b)
                for stop in range(b, n+1, b):
                    sub = minor(a, range(stop), range(stop))
                    piece = interleave(offset(sub, modulus, b), b)
                    assert piece == minor(whole, range(2*stop), range(2*stop))
                    prefixes += 1
                for j in range(b, 2*n, b):
                    assert gcd(det(minor(whole, range(b, b+j), range(j))), modulus) == 1
                    offset_minors += 1
                chains += 1
    print(f"{scalars} scalars, {mixed} with different local choices")
    print(f"{matrices} exhaustive two-by-two diagonal completions")
    print(f"{chains} interleaved matrices, {prefixes} stable prefixes, {offset_minors} unit offset minors")


if __name__ == "__main__":
    main()
