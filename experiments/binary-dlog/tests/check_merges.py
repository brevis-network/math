"""Test the interval merge and moment formulas of paper/compact.tex over prime fields.

Run python3 -BS -Werror tests/check_merges.py. This uses exact integer operations.
Point tests provide checks of the inequalities on these particular inputs only.
"""

from itertools import product
from random import Random

from check_blocks import columns, rank, times
from check_detshort import add, det, eye, minor, mul, tr, zero
from check_diagonal import diagonal, reduce_mod


def inv(a, p):
    n = len(a)
    aug = [x+y for x, y in zip(a, eye(n), strict=True)]
    _, pivot, rel = columns(aug, range(2*n), p)
    assert pivot == list(range(n))
    z = tr([[-v % p for v in rel[n+j][:n]] for j in range(n)])
    assert times(a, z, p) == eye(n)
    return z


def krylov(a, e, t, p):
    out = [[] for _ in a]
    for _ in range(t):
        for row, part in zip(out, e, strict=True):
            row.extend(part)
        e = times(a, e, p)
    return out


def local_row(a, h, t, b, p):
    """Greedy input prefixes, the dual of each last column, and a left test."""
    n = len(a)
    k = krylov(a, h, t, p)
    jj, ii, _ = columns(k, range(n), p)
    r = len(ii)
    left = zero(r, n)
    if r:
        inverse = inv(minor(k, jj, ii), p)
        for row, sub in zip(left, inverse, strict=True):
            for j, x in zip(jj, sub, strict=True):
                row[j] = x
    row = zero(b, n)
    lengths = []
    for j in range(b):
        powers = [i//b for i in ii if i % b == j]
        lengths.append(len(powers))
        assert powers == list(range(len(powers)))
        if powers:
            row[j] = left[ii.index(powers[-1]*b+j)]
    all_rows = tr(krylov(tr(a), tr(row), t, p))
    assert rank(all_rows, p) >= r
    if r:
        chosen = [(lengths[i % b]-1-i//b)*b+i % b for i in ii]
        table = times([all_rows[i] for i in chosen], minor(k, range(n), ii), p)
        assert all(table[i][j] == int(i == j) for i in range(r) for j in range(i+1))
    return row, n-r


def schur(a, j, p):
    rows = range(j, len(a))
    cols = range(j, len(a[0]))
    if j == 0:
        return [row[:] for row in a]
    if j == len(a):
        return []
    k = range(j)
    v = times(inv(minor(a, k, k), p), minor(a, k, cols), p)
    return reduce_mod(add(minor(a, rows, cols), mul(minor(a, rows, k), v), -1), p)


def shifted_limits(a, e, f, local, b, p, bound):
    """Check each diagonal block at zero and the change of span at z=1."""
    n = len(a)
    used = set()
    left, right, direct_left, direct_right = [], [], [], []
    for start, d, h, row in local:
        end = start+len(d)
        count = 0
        diagonal_right, diagonal_left = [], []
        for x in range(1, p):
            if x in used:
                continue
            direct = add(a, diagonal([x]*n), -1)
            small = add(d, diagonal([x]*len(d)), -1)
            if det(direct) % p == 0 or det(small) % p == 0:
                continue
            used.add(x)
            # N_i(0) has unscaled upper rows, a shifted block and a scalar tail.
            test = add(a[:end]+zero(n-end, n), diagonal([0]*start+[x]*(n-start)), -1)
            limit = inv(test, p)
            rr = times(limit, e, p)
            ll = times(times(f, limit, p), diagonal([0]*start+[1]*(n-start)), p)
            assert not any(map(any, rr[end:])) and all(not any(u[:start]) for u in ll)
            shifted = inv(small, p)
            assert rr[start:end] == times(shifted, h, p)
            assert [u[start:end] for u in ll] == times(row, shifted, p)
            right.extend(tr(rr))
            left.extend(ll)
            diagonal_right.extend(tr(rr[start:end]))
            diagonal_left.extend([u[start:end] for u in ll])
            full = inv(direct, p)
            direct_right.extend(tr(times(full, e, p)))
            direct_left.extend(times(f, full, p))
            count += 1
            if count == len(d)//b:
                break
        assert count*b == len(d)
        assert rank(diagonal_right, p) == rank(krylov(d, h, count, p), p)
        assert rank(diagonal_left, p) == rank(krylov(tr(d), tr(row), count, p), p)
    assert min(rank(left, p), rank(right, p)) >= n-bound
    assert rank(direct_right, p) == rank(krylov(a, e, n//b, p), p)
    assert rank(direct_left, p) == rank(krylov(tr(a), tr(f), n//b, p), p)
    return len(used)


def blocks(c, v, groups, b, p):
    u = sum(groups)
    n = (u+1)*b
    e = tr(eye(n)[:b])
    top = eye(n)[-b:]
    for j in range(u):
        top = add(top, v[j*b:(j+1)*b])
    big = reduce_mod(top+c, p)
    for j in range(0, n, b):
        # Eliminate the first j scalar rows of C before the extra row.
        ordered = big[b:b+j]+big[:b]+big[b+j:]
        assert minor(schur(ordered, j, p), range(b), range(b)) == eye(b)
        inv(minor(big, range(j+b), range(j+b)), p)
    # Compute the block factors and L^{-1} E by elimination on [big|E].
    system = [x+y for x, y in zip(big, e, strict=True)]
    upper, f = [], [[] for _ in range(b)]
    start = off = bound = 0
    local_data = []
    for pos, size in enumerate(groups):
        m = (size+int(pos == 0))*b
        local = schur(c, off*b, p)[:size*b]
        local = [row[:(size+1)*b] for row in local]
        small = zero(b, (size+1)*b)+local
        block = tr(eye(len(small))[:b])
        defect = len(small)-rank(krylov(small, block, size+1, p), p)
        d = minor(system, range(m), range(m))
        h = [a[-b:] for a in system[:m]]
        row, actual = local_row(d, h, m//b, b, p)
        local_data.append((start, d, h, row))
        assert actual == defect
        bound += actual
        for j, r in enumerate(row):
            f[j].extend(r)
        for r in times(inv(d, p), system[:m], p):
            upper.append([0]*start+r[:n-start])
        system = schur(system, m, p)
        off += size
        start += m
    left = times(f, upper, p)
    shifts = shifted_limits(big, e, left, local_data, b, p, bound)
    return big, e, left, bound, shifts


def sample(groups, b, p, rng, deficient):
    m = b*sum(groups)
    n = m+b
    low = [[rng.randrange(p) if j < i else int(i == j) for j in range(m)] for i in range(m)]
    v = [[rng.randrange(p) if j//b > i//b else int(j == i) for j in range(n)] for i in range(m)]
    if deficient:
        # Match the first two lower output blocks on the initial reachable space.
        # In the second variant enforce this invariant across the full merge.
        assert groups[0] == 2
        for i in range(2*b):
            for j in range(2*b):
                low[i][j] = int(i == j or i == j+b)
            for j in range(3*b):
                v[i][j] = (int(i == j)-int(i >= b and j == i+b)) % p
            if deficient == 2:
                v[i][3*b:] = [0]*(n-3*b)
    c = times(low, v, p)
    big, e, f, bound, shifts = blocks(c, v, groups, b, p)
    assert not deficient or bound >= b
    degrees = [0]*b + [i for i, length in enumerate(groups) for _ in range(length*b)]
    # The selected sample count is larger than the full Hankel determinant degree.
    degree = 2*sum(groups)*(len(groups)-1)
    assert n*degree < p-1
    hk, right = [], []
    for z in range(1, p):
        r = diagonal([pow(z, g, p) for g in degrees])
        a = times(r, big, p)
        k = krylov(a, e, n//b, p)
        q = tr(krylov(tr(a), tr(f), n//b, p))
        w = times(q, k, p)
        right.append(n-rank(k, p))
        hk.append(n-rank(w, p))
        assert hk[-1] >= right[-1]
        if z <= 3:
            alternative = zero(b, n)+a[b:]
            assert n-rank(krylov(alternative, e, n//b, p), p) == right[-1]
    assert min(right) <= bound and min(hk) <= 2*bound
    if deficient == 2:
        assert min(right) >= b
    assert sum(x-min(hk) for x in hk) <= degree*n
    for trials in (1, 3, p//2, p-1):
        assert min(hk[:trials]) <= 2*bound+degree*n//trials
    return bound, min(hk), sum(x > min(hk) for x in hk), shifts


def coefficients(a0, u, v, f, e, length, p):
    """Return moments keyed by powers of x then z, by two independent methods."""
    n, b = len(a0), len(f)
    # Direct polynomial recurrence for (A0+zUV^T)^j E.
    a1 = times(u, tr(v), p)
    block = [e]
    result = []
    for _ in range(length):
        result.append([times(f, r, p) for r in block])
        buf = [zero(n, b) for _ in range(len(block)+1)]
        for j, r in enumerate(block):
            buf[j] = reduce_mod(add(buf[j], mul(a0, r)), p)
            buf[j+1] = reduce_mod(add(buf[j+1], mul(a1, r)), p)
        block = buf
    # Constant moments, then a formal inverse in the x direction.
    h = [eye(n)]
    for _ in range(length-1):
        h.append(times(a0, h[-1], p))

    def sequence(x, y):
        return [times(times(x, a, p), y, p) for a in h]

    def conv(a, b):
        out = []
        for j in range(length):
            r = zero(len(a[0]), len(b[0][0]))
            for i in range(j+1):
                r = add(r, mul(a[i], b[j-i]))
            out.append(reduce_mod(r, p))
        return out

    term = sequence(f, e)
    assert term == [l[0] for l in result]
    left, middle, right = sequence(f, u), sequence(tr(v), u), sequence(tr(v), e)
    for i in range(1, length):
        local = conv(left, right)
        assert local[:length-i] == [row[i] for row in result[i:]]
        left = conv(left, middle)
    return sum(len(row) for row in result)


def main():
    assert __debug__
    p = 257
    rng = Random(140031)
    cases, points, losses = 0, 0, 0
    defect = singular = shifts = 0
    for groups, b in product(([1, 1], [1, 2], [2, 1], [2, 2], [2, 1, 1], [2, 2, 1]), (1, 2)):
        for bad in range(1+2*int(groups[0] == 2)):
            bound, h, excess, used = sample(groups, b, p, rng, bad)
            shifts += used
            cases += 1
            points += p-1
            losses += excess
            defect += bound > 0
            singular += h > 0
    assert min(defect, losses, singular) > 0
    print(cases, "merges,", defect, "with a deficient child,", singular, "singular at all points")
    print(points, "field evaluations,", losses, "with excess corank")
    print(shifts, "shifted inverse pairs, including left and right triangular limits")
    total = 0
    for n, b, r in product((4, 7, 11), (1, 2), (1, 3)):
        def arbitrary(m, k):
            return [[rng.randrange(p) for _ in range(k)] for _ in range(m)]
        total += coefficients(arbitrary(n, n), arbitrary(n, r), arbitrary(n, r),
                              arbitrary(b, n), arbitrary(n, b), 10, p)
    print(total, "bivariate moment blocks checked")


if __name__ == "__main__":
    main()
