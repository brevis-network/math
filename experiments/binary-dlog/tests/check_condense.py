"""Exact checks of the two-sided folded evaluations in paper/condense.tex.

Run python3 -BS -Werror tests/check_condense.py. Only Python integers are
used. Dense data in this file are a test oracle for the small instances.
Prime factors check the results and are not passed to the extraction routine.
"""

from collections import Counter
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from random import Random

from check_blocks import Nonunit, columns, flatten, rank, solve, times
from check_detshort import add, eye, minor, mul, tr, zero
from check_diagonal import reduce_mod
from check_merges import inv


def size(a):
    return max(abs(x) for row in a for x in row)


def check_order(theta, length, m):
    assert gcd(theta, m) == 1
    assert all(gcd(pow(theta, i, m)-1, m) == 1 for i in range(1, length))


def ratio(length, m):
    """Find an element of order at least length at every surviving prime."""
    def is_one(x):
        g = gcd(x-1, m)
        if 1 < g < m:
            raise Nonunit(m, (x-1) % m)
        return g == m

    base, e = 1, 1
    for a in range(2, length+1):
        if is_one(pow(a, e, m)):
            continue
        z = 1
        for j in range(1, length):
            z = z*a % m
            if is_one(z):
                break
        else:
            return a
        joined = lcm(e, j)
        assert joined >= 2*e
        # Assign the prime powers missing from e to j, including their full parts.
        second = gcd(joined, pow(joined//e, joined.bit_length(), joined))
        first = joined//second
        assert gcd(first, second) == 1 and e % first == j % second == 0
        base = pow(base, e//first, m)*pow(a, j//second, m) % m
        e = joined
        if e >= length:
            return base
    raise ArithmeticError("the subgroup remained too small")


def convolution(a, b, m):
    """Unreduced integer convolution, then reduction with no carries across slots."""
    shift = (min(len(a), len(b))*(m-1)**2).bit_length()
    x = sum((v % m) << (i*shift) for i, v in enumerate(a))
    y = sum((v % m) << (i*shift) for i, v in enumerate(b))
    z = x*y
    mask = (1 << shift)-1
    return [((z >> (i*shift)) & mask) % m for i in range(len(a)+len(b)-1)]


def make_evaluation(theta, n, rows, m):
    """Lift the three factors before passing to any auxiliary modulus."""
    diag = [pow(theta, -j*(j-1)//2, m) for j in range(max(rows, n))]
    center = [pow(theta, j*(j-1)//2, m) for j in range(rows+n-1)]

    def apply(a, modulus):
        assert len(a) == n
        out = []
        for col in tr(a):
            data = [x*diag[i] for i, x in enumerate(col)]
            conv = convolution(center, data[::-1], modulus)
            out.append([diag[i]*conv[i+n-1] % modulus for i in range(rows)])
        return tr(out)
    return apply


def aux_primes():
    p = 2
    while True:
        if all(p % j for j in range(2, isqrt(p)+1)):
            yield p
        p += 1


def reconstruct(function, bound, counts):
    """Reconstruct only the requested rows and columns by centered CRT."""
    current, values = 1, None
    for p in aux_primes():
        q = p
        while q.bit_length() < 13:
            q *= p
        residue = function(q)
        counts["auxiliary products"] += 1
        if values is None:
            values = [0]*len(residue)
        inv_current = pow(current, -1, q)
        values = [v+current*((s-v)*inv_current % q) for v, s in zip(values, residue, strict=True)]
        current *= q
        if current > 2*bound:
            break
    result = [x-current if 2*x > current else x for x in values]
    assert max(map(abs, result)) <= bound
    return result


def measured(n, h, m, theta, original, bound, factors, counts, selected=None):
    """Two-sided diagonal windows, or two thin products after pivot selection."""
    width = 2*h
    blocks = (4*n+h-1)//h
    length = width*blocks
    assert length <= 10*n
    apply = make_evaluation(theta, n, length, m)
    height = bound+sum(len(y)*size(x)*size(y) for x, y in factors)

    def at(q):
        a = original(q)
        for x, y in factors:
            a = reduce_mod(add(a, mul(x, y), -1), q)
        left = apply(a, q)
        if selected is None:
            both = tr(apply(tr(left), q))
            return [v for i, row in enumerate(both) for v in row[i//width*width:(i//width+1)*width]]
        ii, jj = selected
        right = apply(tr(a), q)
        return [v for tab, idx in ((left, ii), (right, jj)) for j in idx for v in tab[j]]

    data = reconstruct(at, height*(n*m**3)**2, counts)
    if selected is None:
        rows = [[x % m for x in data[i:i+width]] for i in range(0, len(data), width)]
        return [rows[i:i+width] for i in range(0, len(rows), width)]
    rows = [[x % m for x in data[i:i+n]] for i in range(0, len(data), n)]
    return rows[:len(rows)//2], tr(rows[len(rows)//2:])


def extract(m, n, h, original, bound, counts):
    """No factors, rank or true entries of the target are supplied."""
    theta = ratio(12*n, m)
    check_order(theta, 12*n, m)
    factors = []
    for _ in range(h.bit_length()+1):
        windows = measured(n, h, m, theta, original, bound, factors, counts)
        counts["windows"] += len(windows)
        best = 0
        for pos, window in enumerate(windows):
            jj, ii, _ = columns(window, range(len(window)), m)
            if len(jj) > best:
                best = len(jj)
                block = minor(window, jj, ii)
                selected = ([i+pos*2*h for i in jj], [i+pos*2*h for i in ii])
        if not best:
            return factors
        at, tb = measured(n, h, m, theta, original, bound, factors, counts, selected)
        factors.append((tb, times(inv(block, m), at, m)))
        counts["positive steps"] += 1
        assert sum(len(y) for _, y in factors) <= h
    raise ArithmeticError("more than a logarithmic number of nonempty steps")


def branches(m, n, h, original, bound, counts):
    todo = [m]
    while todo:
        d = todo.pop()
        try:
            yield d, extract(d, n, h, original, bound, counts)
        except Nonunit as exc:
            modulus, x = exc.args
            assert modulus == d
            g = gcd(x, d)
            other = d//gcd(d, pow(g, d.bit_length(), d))
            assert 1 < g < d and gcd(g, other) == 1
            counts["splits"] += 1
            if g*other != d:
                counts["precision drops"] += 1
            todo.append(g)
            if other > 1:
                todo.append(other)


def oracle(a, h, m, primes, counts, original=None, bound=None):
    """Check the returned low-rank factorization against the dense matrix."""
    n = len(a)
    if original is None:
        def original(q):
            return reduce_mod(a, q)
        bound = size(a)
    result = list(branches(m, n, h, original, bound, counts))
    assert all(gcd(d, e) == 1 for (d, _), (e, _) in combinations(result, 2))
    assert all(prod(d for d, _ in result) % p == 0 for p in primes)
    for d, factors in result:
        assert m % d == 0
        r = reduce_mod(a, d)
        for x, y in factors:
            after = reduce_mod(add(r, mul(x, y), -1), d)
            for p in primes:
                if d % p == 0:
                    before = rank(r, p)
                    assert len(y)*2 >= before and rank(after, p)+len(y) == before
            r = after
        assert r == zero(n, n)
        if factors:
            together = flatten([[x for x, _ in factors]])
            assert len(columns(together, range(len(together[0])), d)[0]) == len(together[0])
    counts["systems"] += 1
    return result


def planted_spaces(counts):
    n, h, p = 36, 12, 1009
    g = ratio(12*n, p)
    # Column j vanishes at every point of the j-th window. The distinct
    # trailing degrees keep the original twelve columns independent.
    cols = []
    for j in range(h):
        f = [0]*j+[1]
        for i in range(2*h*j, 2*h*(j+1)):
            t = pow(g, i, p)
            f = [(a-t*b) % p for a, b in zip([0]+f, f+[0], strict=True)]
        cols.append(f+[0]*(n-len(f)))
    x = tr(cols)
    assert rank(x, p) == h
    a = mul(x, eye(n)[:h])
    evaluations = [[pow(g, i*j, p) for j in range(n)] for i in range(2*h*h)]
    windows = measured(n, h, p, g, lambda q: reduce_mod(a, q), size(a), [], counts)
    losses = []
    for j, w in enumerate(windows):
        v = evaluations[2*h*j:2*h*(j+1)]
        assert w == times(times(v, a, p), tr(v), p)
        assert rank(w, p) < h
        losses.append(h-rank(times(v, x, p), p))
    assert sum(losses)*(h+1) <= h*(n-1)
    result = oracle(a, h, p, [p], counts)
    assert len(result) == 1 and len(result[0][1]) > 1
    print("All windows singular, pivot widths", [len(y) for _, y in result[0][1]])


def prime_powers(counts):
    rng = Random(27532)
    for n in (4, 7, 9):
        for h in (1, 2, n//2, n):
            for m, primes in ((131, [131]), (257**2, [257]), (131*137, [131, 137]),
                              (193*257**2, [193, 257])):
                a = [[rng.randrange(-10, 11) for _ in range(h)] for _ in range(n)]
                b = [[rng.randrange(-10, 11) for _ in range(n)] for _ in range(h)]
                for scale in (1, primes[-1]):
                    x = [[v*scale for v in row] for row in mul(a, b)]
                    result = oracle(x, h, m, primes, counts)
                    if scale > 1 and m % scale**2 == 0 and size(x):
                        assert all(d % scale**2 for d, _ in result)
                        counts["nilpotent tests"] += 1


def initial_examples(counts):
    """Recompute a lifted displacement formula modulo each small auxiliary power."""
    for t in (2, 3, 4):
        for b in (1, 2):
            n = t*b
            p = 257
            m = p**2
            diagonal = eye(n)
            diagonal[0][0] = m
            a = [row[1:]+row[:1] for row in diagonal]
            e = tr(eye(n)[::t])
            kblocks, y, moments = [], [], []
            cur, left = e, tr(e)
            for j in range(2*t-1):
                if j < t:
                    kblocks.insert(0, cur)
                    left = mul(left, a)
                    y.extend(left)
                cur = mul(a, cur)
                moments.append(reduce_mod(mul(tr(e), cur), m))
            k = flatten([kblocks])
            data = []
            w, g, h = solve(moments, m, [p], data)
            d, v, first = data
            assert 1 <= h <= n
            raw = reduce_mod(add(eye(n), mul(mul(k, g), y), -1), m)
            z = times(times(k, g, m), w, m)
            assert rank(z, p) >= n-h and times(raw, z, m) == zero(n, n)

            def original(q, d=d, v=v, first=first, k=k, y=y, t=t, n=n):
                whole = []
                for i in range(t):
                    row = [first[i]]
                    for j in range(1, t):
                        block = mul(d[i], v[j])
                        if i:
                            block = add(block, whole[i-1][j-1])
                        row.append(reduce_mod(block, q))
                    whole.append(row)
                return reduce_mod(add(eye(n), mul(mul(k, flatten(whole)), y), -1), q)
            assert original(m) == raw
            oracle(raw, h, m, [p], counts, original, 1+n*n*size(k)*size(y)*(m+2*n*m*m))
            counts["displacement examples"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    summary = Counter()
    planted_spaces(summary)
    prime_powers(summary)
    initial_examples(summary)
    print(dict(sorted(summary.items())))
