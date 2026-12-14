"""Integer and finite-field checks for the mixed plane products in paper/mixed.tex.

Run python3 -BS -Werror tests/check_mixed.py. The first part reconstructs
all nonzero-point incidences at q=8. The second follows one nontrivial
choice of exponent and carries through the full integer specializations,
three groups and their transpose. Repeated planes are intentional.
"""

import sys
from collections import defaultdict
from functools import cache, lru_cache
from itertools import product
from math import comb, isqrt
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.binary import Binary

# (Z/128Z)[T]/(T^6+T+1). All integer counts here are strictly less than 128.
K = Binary(67)
Q = 8
N = 63
TAU = 7
MOD = 1 << TAU
ZERO = (0,)*6
ONE = (1,)+(0,)*5


def plus(a, b):
    return tuple((x+y) % MOD for x, y in zip(a, b, strict=True))


def scale(a, c):
    return tuple(x*c % MOD for x in a)


def reduce_coefficients(data):
    z = list(data)+[0]*6
    for j in reversed(range(6, len(data))):
        z[j-6] -= z[j]
        z[j-5] -= z[j]
    return tuple(y % MOD for y in z[:6])


@lru_cache(maxsize=65536)
def times(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    if a == ONE or b == ONE:
        return b if a == ONE else a
    c = [0]*11
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return reduce_coefficients(c)


@lru_cache(maxsize=16384)
def power(a, v):
    if not v:
        return ONE
    b = power(a, v//2)
    return times(times(b, b), a if v % 2 else ONE)


def lift(x):
    y = tuple((x >> i) & 1 for i in range(6))
    z = power(y, 1 << 12)
    assert tuple(t % 2 for t in z) == y and power(z, 64) == z
    return z


LIFTS = [lift(x) for x in range(64)]
BASE = [x for x in range(64) if K.power(x, Q) == x]
assert len(BASE) == Q


def parameters(row, j):
    c, u, w = row
    return (c, *(power(LIFTS[x], 1 << j) for x in (u, K.power(u, Q), w)))


def terms(v, a, b, c):
    # Coefficient of X^a Y^b in (cXY+uX+tY+w)^v.
    for k in range(max(0, a+b-v), min(a, b)+1):
        if k and not c:
            continue
        s = comb(v, k)*comb(v-k, a-k)*comb(v-a, b-k)
        yield s % MOD, a-k, b-k, v-a-b+k


def local(params, v, a, b):
    c, u, y, w = params
    value = ZERO
    for mult, i, j, k in terms(v, a, b, c):
        monomial = times(times(power(u, i), power(y, j)), power(w, k))
        value = plus(value, scale(monomial, mult))
    return value


def frequencies(row):
    # Sum the unrolled expansion, reducing exponents modulo 63.
    output = [ONE]+[ZERO]*(N-1)
    for v in range(TAU, 2*TAU):
        s = -sum(comb(2*TAU-1, j)*comb(2*TAU-1-j, v-j)*(-1)**(v-j)
                 for j in range(TAU, v+1)) % MOD
        if not s:
            continue
        current = {0: ONE}
        for j in range(3):
            data = parameters(row, j)
            step = defaultdict(lambda: ZERO)
            for a, b in product(range(v+1), repeat=2):
                k = ((a+Q*b) << j) % N
                step[k] = plus(step[k], local(data, v, a, b))
            buf = defaultdict(lambda: ZERO)
            for a, x in current.items():
                for b, y in step.items():
                    if x != ZERO and y != ZERO:
                        k = (a+b) % N
                        buf[k] = plus(buf[k], times(x, y))
            current = buf
        for i, a in current.items():
            output[i] = plus(output[i], scale(a, s))
    return output


def incidence(row, x):
    c, u, w = row
    y = K.power(x, Q)
    z = K.mul(c, K.mul(x, y)) ^ K.mul(u, x) ^ K.mul(K.power(u, Q), y) ^ w
    assert z in BASE
    return int(z == 0)


def check_incidence(rows, rng):
    actual = [[incidence(row, x) for x in range(1, 64)] for row in rows]
    values = [rng.randrange(2) for _ in rows]
    inputs = [rng.randrange(2) for _ in range(N)]
    powers = [[power(x, i) for i in range(N)] for x in LIFTS[1:]]

    def dot(a, b):
        out = ZERO
        for x, y in zip(a, b, strict=True):
            out = plus(out, times(x, y))
        return out

    def total(v, row):
        out = ZERO
        for a, b in zip(v, row, strict=True):
            if a:
                out = plus(out, b)
        return out

    f = [frequencies(row) for row in rows]
    moments = [total(inputs, col) for col in zip(*powers)]
    for r, expected in zip(f, actual, strict=True):
        assert [dot(r, y) for y in powers] == [scale(ONE, z) for z in expected]
        assert dot(r, moments) == scale(ONE, sum(x*y for x, y in zip(inputs, expected, strict=True)))
    back = [total(values, col) for col in zip(*f)]
    for r, expected in zip(powers, zip(*actual), strict=True):
        assert dot(r, back) == scale(ONE, sum(x*y for x, y in zip(values, expected, strict=True)))
    print(len(rows)*N, "incidences and both product directions in the lifted ring")


# Three intervals of one position. All six boundary carries are 3.
# e_j + c_j = bit_j + 2*c_(j+1), so e_j = 3 + bit_j.
V = 7
WIDTH = 2
FOUR = range(4)
CELLS = tuple(product(FOUR, repeat=3))


def frequency(a, b, c):
    return (a & 1)+2*(b & 1)+4*(c & 1)+8*(a//2)+16*(b//2)+32*(c//2)


def local_table(params, scalar):
    return [scalar(params, V, 3+(s & 1), 3+(s >> 1)) for s in FOUR]


def direct(keys, inputs, weights):
    forward = [[ZERO]*WIDTH for _ in keys]
    reverse = [[ZERO]*WIDTH for _ in range(N)]
    for i, key in enumerate(keys):
        left, middle, right = (local_table(x, local) for x in key)
        for a, b, c in CELLS:
            h = frequency(a, b, c)
            if h == N:
                continue
            entry = times(times(left[a], middle[b]), right[c])
            for j in range(WIDTH):
                forward[i][j] = plus(forward[i][j], times(entry, inputs[h][j]))
                reverse[h][j] = plus(reverse[h][j], times(entry, weights[i][j]))
    return [v for line in forward+reverse for v in line]


def contract(p, z, keys, inputs, weights):
    @cache
    def evaluate(a):
        b = 0
        for c in reversed(a):
            b = (b*z+c) % p
        return b

    def scalar(data, v, a, b):
        c, u, y, w = data
        return sum(s*pow(u, i, p)*pow(y, j, p)*pow(w, k, p)
                   for s, i, j, k in terms(v, a, b, c)) % p

    indices = defaultdict(list)
    tables = []
    for i, key in enumerate(keys):
        row = [(c, evaluate(u), evaluate(y), evaluate(w)) for c, u, y, w in key]
        indices[row[0]].append(i)
        tables.append([local_table(data, scalar) for data in row[1:]])
    # The all-ones frequency is omitted in both directions.
    x = [[evaluate(a) for a in line] for line in inputs]+[[0]*WIDTH]
    y = [[evaluate(a) for a in line] for line in weights]
    fwd = [[0]*WIDTH for _ in keys]
    rev = [[0]*WIDTH for _ in range(N+1)]
    for g, rows in indices.items():
        left = local_table(g, scalar)
        for j in range(WIDTH):
            block = [[sum(left[a]*x[frequency(a, b, c)][j] for a in FOUR) % p
                      for c in FOUR] for b in FOUR]
            back = [[0]*4 for _ in FOUR]
            for i in rows:
                mid, right = tables[i]
                temp = [sum(mid[b]*block[b][c] for b in FOUR) % p for c in FOUR]
                fwd[i][j] = sum(t*u for t, u in zip(temp, right, strict=True)) % p
                for b, c in product(FOUR, repeat=2):
                    back[b][c] = (back[b][c]+mid[b]*right[c]*y[i][j]) % p
            for a, b, c in CELLS:
                h = frequency(a, b, c)
                rev[h][j] = (rev[h][j]+left[a]*back[b][c]) % p
    return [x for row in fwd+rev[:N] for x in row]


def interpolation_matrix(length, p):
    # Coefficients of the Lagrange polynomial for each integer 0,...,length-1.
    g = [1]
    for j in range(length):
        g = [(x-j*y) % p for x, y in zip([0]+g, g+[0], strict=True)]
    rows = []
    for i in range(length):
        q = [0]*length
        q[-1] = g[-1]
        for j in reversed(range(length-1)):
            q[j] = (g[j+1]+i*q[j+1]) % p
        a = sum(pow(i, j, p)*x for j, x in enumerate(q)) % p
        rows.append([pow(a, -1, p)*x % p for x in q])
    return list(zip(*rows))


def check_contraction(rows, rng):
    def elements(n):
        return [[tuple(rng.randrange(MOD) for _ in range(6)) for _ in range(WIDTH)]
                for _ in range(n)]
    keys = [[parameters(row, j) for j in range(3)] for row in rows]
    x, y = elements(N), elements(len(rows))
    exact = direct(keys, x, y)
    degree = 5*(3*V+1)
    bound = max(N, len(rows))*4**(3*V)*(6*(MOD-1))**(3*V+1)
    values = [[0]*(degree+1) for _ in exact]
    current = 1
    p = 1000001
    count = 0
    while current <= bound:
        while any(p % r == 0 for r in range(2, isqrt(p)+1)):
            p += 2
        interp = interpolation_matrix(degree+1, p)
        samples = [contract(p, z, keys, x, y) for z in range(degree+1)]
        inv = pow(current, -1, p)
        for out, column in zip(values, zip(*samples), strict=True):
            for j, row in enumerate(interp):
                residue = sum(u*v for u, v in zip(row, column, strict=True)) % p
                out[j] += current*((residue-out[j])*inv % p)
        count += 1
        current *= p
        p += 2
    assert all(max(r) <= bound for r in values)
    assert [reduce_coefficients(r) for r in values] == exact
    print(count, "primes,", count*(degree+1), "specializations,", len(exact),
          "three-part outputs including the transpose")


def main():
    assert __debug__
    rng = Random(857133)
    rows = [(1, 0, 0), (1, 0, 1), (0, 1, 0), (1, 3, BASE[-1]), (0, 35, BASE[-2])]
    rows.extend((rng.randrange(2), rng.randrange(1, 64), rng.choice(BASE)) for _ in range(6))
    rows.extend([rows[2], rows[3]])
    assert sorted(frequency(*cell) for cell in CELLS) == list(range(64))
    check_incidence(rows, rng)
    check_contraction(rows, rng)


if __name__ == "__main__":
    main()
