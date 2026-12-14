"""Small independent checks of the block solves in paper/blocks.tex and compact.tex.

Run python3 -BS -Werror tests/check_blocks.py. Only integer arithmetic is used.
A nonzero nonunit at a required pivot is reported, never silently discarded.
"""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from check_detshort import add, det, eye, minor, mul, tr, zero
from check_diagonal import diagonal, interleave, invert, offset, reduce_mod


class Nonunit(Exception):
    """Nonzero pivot that needs a modulus change."""


def columns(matrix, order, m):
    """Echelon form, with a dependence for each rejected column."""
    pivots, relations = {}, {}
    n = len(matrix[0])
    for j in order:
        x = [row[j] % m for row in matrix]
        y = [int(i == j) for i in range(n)]
        for r, (_, a, b) in pivots.items():
            y = [(s-x[r]*t) % m for s, t in zip(y, b, strict=True)]
            x = [(s-x[r]*t) % m for s, t in zip(x, a, strict=True)]
        r = next((r for r, t in enumerate(x) if t), None)
        if r is None:
            relations[j] = y
        else:
            if gcd(m, x[r]) > 1:
                raise Nonunit(m, x[r])
            d = pow(x[r], -1, m)
            pivots[r] = (j, [d*t % m for t in x], [d*t % m for t in y])
    return list(pivots), [v[0] for v in pivots.values()], relations


def rank(matrix, p):
    return len(columns(matrix, range(len(matrix[0])), p)[0])


def times(a, b, m):
    return reduce_mod(mul(a, b), m)


def convolution(a, b, length, m):
    out = [zero(len(a[0]), len(b[0][0])) for _ in range(length)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i+j >= length:
                break
            out[i+j] = reduce_mod(add(out[i+j], mul(x, y)), m)
    return out


def approximants(s, shift, m):
    """Column approximant basis at order len(s), with exact shifted degrees."""
    length = len(s)
    n = len(shift)
    if length == 1:
        order = sorted(range(n), key=lambda j: (shift[j], j))
        _, pivots, relations = columns(s[0], order, m)
        v = [zero(n, n), zero(n, n)]
        degrees = shift[:]
        for j in pivots:
            v[1][j][j] = 1
            degrees[j] += 1
        for j, rel in relations.items():
            for i, x in enumerate(rel):
                v[0][i][j] = x
        return v, degrees
    k = length//2
    left, middle = approximants(s[:k], shift, m)
    residual = convolution(s, left, length, m)
    assert residual[:k] == [zero(len(s[0]), n)]*k
    right, degrees = approximants(residual[k:], middle, m)
    return convolution(left, right, length+1, m), degrees


def inverse_at_infinity(u, shift, degrees, length, m):
    """Expand the normalized inverse by coefficient recursion, independently of Newton."""
    n = len(shift)
    h = [zero(n, n) for _ in range(length)]
    for k, a in enumerate(u):
        for i, row in enumerate(a):
            for j, x in enumerate(row):
                if x:
                    d = degrees[j]-shift[i]-k
                    assert d >= 0
                    h[d][i][j] = x
    assert all(h[0][i][j] == int(i == j) for i in range(n) for j in range(i+1))
    result = [invert(h[0], m)]
    for k in range(1, length):
        total = zero(n, n)
        for j in range(1, k+1):
            total = add(total, mul(h[j], result[k-j]), -1)
        result.append(times(result[0], total, m))
    assert convolution(result, h, length, m) == [eye(n)] + [zero(n, n)]*(length-1)
    return result


def flatten(blocks):
    return [[a for block in row for a in block[i]]
            for row in blocks for i in range(len(row[0]))]


def solve(f, m, primes, representation=None):
    """Return the Toeplitz matrix, its generalized inverse and its nullity."""
    t = (len(f)+1)//2
    b = len(f[0])
    n = b*t
    w = flatten([[f[t-1+i-j] for j in range(t)] for i in range(t)])
    s = [[row+[(m-1)*int(k == 0 and i == j) for j in range(b)]
          for i, row in enumerate(a)] for k, a in enumerate(f)]
    shift = [0]*b+[1]*b
    u, degrees = approximants(s, shift, m)
    assert convolution(s, u, len(s), m) == [zero(b, 2*b)]*len(s)
    h = sum(max(t-d, 0) for d in degrees)
    kernel = [[u[i-r][l][j] if i >= r else 0 for i in range(t) for l in range(b)]
              for j, d in enumerate(degrees) for r in range(t-d)]
    assert len(kernel) == h
    if h:
        assert times(w, tr(kernel), m) == zero(n, h)
    for prime in primes:
        assert rank(w, prime) == n-h
        if h:
            assert rank(kernel, prime) == h

    inv = inverse_at_infinity(u, shift, degrees, 2*t+1, m)
    # Coefficient V_e of T^e in the last b columns of U^{-1}.
    def v(e):
        result = zero(2*b, b)
        for i in range(2*b):
            k = 1-degrees[i]-e
            if k >= 0:
                result[i] = inv[k][i][b:]
        return result

    # Compare the polynomial-part formula with the displacement recurrence.
    g = []
    for i in range(t):
        row = []
        for j in range(t):
            block = zero(b, b)
            for r in range(i+1):
                block = add(block, mul(u[i-r][:b], v(r-t+1-j)))
            block = reduce_mod(block, m)
            if j:
                prev = g[i-1][j-1] if i else zero(b, b)
                assert block == reduce_mod(add(prev, mul(u[i][:b], v(1-t-j))), m)
            row.append(block)
        g.append(row)
    if representation is not None:
        representation.extend(([a[:b] for a in u[:t]], [v(1-t-j) for j in range(t)],
                               [row[0] for row in g]))
    dense = flatten(g)
    assert times(times(w, dense, m), w, m) == w
    return w, dense, h


def krylov_test(t, b, p, rng, singular):
    """Interleaved symmetric pencil, column reversal and the defect correction."""
    n = b*t
    if singular:
        # An invertible matrix with a repeated block, so the exploration misses columns.
        sym = interleave(eye(n), b)
    else:
        l = [[rng.randrange(p) if i > j else int(i == j) for j in range(n)] for i in range(n)]
        u = [[rng.randrange(p) if i < j else int(i == j) for j in range(n)] for i in range(n)]
        sym = interleave(offset(times(l, u, p), p, b), b)
    scales = [1] + [rng.randrange(1, p) for _ in range(2*t-1)]
    r = diagonal([x for x in scales for _ in range(b)])
    ri = diagonal([pow(x, -1, p) for x in scales for _ in range(b)])
    a = times(r, sym, p)
    assert det(a) % p
    moment = []
    powers = []
    z = tr(eye(2*n)[:b])
    for j in range(1, 4*t):
        if j <= 2*t:
            powers.append(z)
        z = times(a, z, p)
        moment.append(z[:b])
    k = flatten([powers])
    left = times(tr(k), ri, p)
    w = times(times(left, a, p), k, p)
    assert w == times(times(tr(k), sym, p), k, p)
    order = [j*b+i for j in reversed(range(2*t)) for i in range(b)]
    toeplitz, g, h = solve(moment, p, [p])
    assert toeplitz == minor(w, range(2*n), order)
    assert h <= 2*(2*n-rank(k, p))
    g = [g[i] for i in order]
    assert times(times(w, g, p), w, p) == w
    q = times(times(k, g, p), left, p)
    c1 = reduce_mod(add(eye(2*n), times(q, a, p), -1), p)
    c2 = reduce_mod(add(eye(2*n), times(a, q, p), -1), p)
    d = times(a, c1, p)
    assert d == times(c2, a, p)
    jcols, icols, _ = columns(d, range(2*n), p)
    assert len(icols) <= h
    if icols:
        inv = invert(minor(d, jcols, icols), p)
        l = minor(c1, range(2*n), icols)
        rr = minor(c2, jcols, range(2*n))
        corrected = reduce_mod(add(q, times(l, times(inv, rr, p), p)), p)
        probe = [[rng.randrange(p) for _ in range(3)] for _ in range(2*n)]
        narrow = times(inv, times(rr, probe, p), p)
        assert times(corrected, probe, p) == reduce_mod(add(times(q, probe, p), mul(l, narrow)), p)
    else:
        corrected = q
    assert times(a, corrected, p) == times(corrected, a, p) == eye(2*n)
    return int(bool(icols))


def initial_test(t, b, p, rng):
    """The odd determinant argument and the two final eliminations."""
    n = b*t
    raw = [[2*rng.randrange(p)+int(i == j) for j in range(n)] for i in range(n)]
    a = [row[1:]+row[:1] for row in raw]
    e = eye(n)[::t]
    x, y = tr(e), e
    blocks, rows, moments = [], [], []
    for j in range(1, 2*t):
        if j <= t:
            blocks.insert(0, x)
            y = mul(y, a)
            rows.extend(y)
        x = mul(a, x)
        moments.append(reduce_mod(mul(e, x), p))
    k = flatten([blocks])
    assert det(k) % 2 and det(rows) % 2
    w, g, h = solve(moments, p, [p])
    assert times(rows, k, p) == w
    projector = reduce_mod(add(eye(n), times(k, times(g, rows, p), p), -1), p)
    _, indices, _ = columns(projector, range(n), p)
    assert len(indices) <= h
    _, _, actual = columns(a, range(n), p)
    if not indices:
        assert not actual
        return 0
    z = minor(projector, range(n), indices)
    _, _, rel = columns(times(a, z, p), range(len(indices)), p)
    assert len(rel) == len(actual)
    if actual:
        basis = times(z, tr(list(rel.values())), p)
        assert times(a, basis, p) == zero(n, len(actual))
        assert times(projector, basis, p) == basis
        assert rank(basis, p) == len(actual)
    return len(actual)


def main():
    assert __debug__
    rng = Random(431812)
    counts = Counter()
    for m, primes in [(3, [3]), (9, [3]), (15, [3, 5]), (25, [5]), (35, [5, 7]), (101, [101])]:
        def check(f, m=m, primes=primes):
            try:
                _, _, h = solve(f, m, primes)
                counts["accepted"] += 1
                counts["singular"] += int(bool(h))
                counts["composite"] += int(m not in primes)
            except Nonunit as exc:
                _, x = exc.args
                assert m not in primes and x % m and gcd(m, x) > 1
                counts["nonunit"] += 1
                # Compare each reduction with a newly computed kernel.
                for p in primes:
                    solve([reduce_mod(a, p) for a in f], p, [p])
                    counts["reductions"] += 1
        if m <= 15:
            for abc in product(range(m), repeat=3):
                check([[[x]] for x in abc])
        for t, b in product(range(1, 6), range(1, 4)):
            check([zero(b, b)]*(2*t-1))
            for _ in range(5):
                f = [[[rng.randrange(m) for _ in range(b)] for _ in range(b)]
                     for _ in range(2*t-1)]
                check(f)
                if t > 1:
                    check([zero(b, b)]*t+f[t:])
    for p, b, t in product((3, 7, 101), (1, 2, 3), (1, 2, 3, 4)):
        for singular in (True, False):
            counts["corrected"] += krylov_test(t, b, p, rng, singular)
            counts["krylov"] += 1
        for _ in range(5):
            counts["initial_nontrivial"] += int(bool(initial_test(t, b, p, rng)))
            counts["initial"] += 1
    assert min(counts.values()) > 0 and counts["nonunit"] < counts["reductions"]
    print("Toeplitz", {k: counts[k] for k in ("accepted", "singular", "composite", "nonunit", "reductions")})
    print("Interleaved", counts["krylov"], "with nonempty correction", counts["corrected"])
    print("Initial solves", counts["initial"], "with nontrivial kernel", counts["initial_nontrivial"])


if __name__ == "__main__":
    main()
