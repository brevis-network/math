"""Check the streamed construction in paper/budget.tex against dense arrays.

Only small synthetic matrices are used. The oracle side of this test holds
the full arrays to compare every entry with the panel computation.
Run python3 -BS -Werror tests/check_panels.py.
"""

from collections import Counter
from itertools import product
from random import Random

from check_blocks import Nonunit, columns, flatten, rank, solve, times
from check_detshort import add, eye, tr, zero
from check_diagonal import reduce_mod


def forward(a, e, x, t, modulus):
    """K X for K=[A^(t-1) E,...,E]."""
    b = len(e[0])
    y = zero(len(a), len(x[0]))
    for j in range(t):
        z = times(e, x[j*b:(j+1)*b], modulus)
        y = reduce_mod(add(times(a, y, modulus), z), modulus)
    return y


def right(a, e, x, t, modulus):
    """X Y where Y stacks E^T A,...,E^T A^t."""
    b = len(e[0])
    y = zero(len(x), len(a))
    for j in reversed(range(t)):
        z = times([row[b*j:b*(j+1)] for row in x], tr(e), modulus)
        y = times(add(y, z), a, modulus)
    return y


def panels(a, e, t, data, step, m):
    """Emit only the current panel of I-K G Y. Index panels by block columns."""
    b, n = len(e[0]), len(a)
    d, v, first = data
    for start in range(0, t, step):
        j0, j1 = b*start, b*min(t, start+step)
        partial = []
        previous = None
        for top in range(0, t, step):
            stop = min(t, top+step)
            # One product for all of the displacement terms in a row panel.
            changes = times(flatten([[x] for x in d[top:stop]]), flatten([v]), m)
            slab = []
            for i in range(top, stop):
                row = [first[i]]
                delta = changes[(i-top)*b:(i-top+1)*b]
                for j in range(1, t):
                    term = [line[b*j:b*(j+1)] for line in delta]
                    if previous:
                        term = reduce_mod(add(term, previous[j-1]), m)
                    row.append(term)
                slab.append(row)
                previous = row
            partial.extend(line[j0:j1] for line in right(a, e, flatten(slab), t, m))
        assert len(partial) == n
        # Avoid constructing an entire identity matrix on the streamed side.
        identity = [[int(i == j) for j in range(j0, j1)] for i in range(n)]
        yield j0, reduce_mod(add(identity, forward(a, e, partial, t, m), -1), m)


def small(t, b, m, primes, integer_matrix, stats):
    n = t*b
    # The same mod-two permutation is used to make the two Krylov matrices.
    a = reduce_mod([r[1:]+r[:1] for r in integer_matrix], m)
    e = tr(eye(n)[::t])
    krows = []
    yrows = []
    moments = []
    r, s = e, tr(e)
    for i in range(2*t-1):
        if i < t:
            krows.insert(0, r)
            s = times(s, a, m)
            yrows.extend(s)
        r = times(a, r, m)
        moments.append(times(tr(e), r, m))
    data = []
    w, g, h = solve(moments, m, primes, data)
    k = flatten([krows])
    assert times(yrows, k, m) == w
    actual = reduce_mod(add(eye(n), times(k, times(g, yrows, m), m), -1), m)
    for step in sorted({1, 2, 3, t}):
        basis = []
        for first, part in panels(a, e, t, data, step, m):
            assert part == [row[first:first+len(part[0])] for row in actual]
            stats["entries"] += len(part)*len(part[0])
            stats["panels"] += 1
            if len(part[0]) < step*b:
                stats["short"] += 1
            merged = basis+tr(part)
            _, chosen, _ = columns(tr(merged), range(len(merged)), m)
            basis = [merged[j] for j in chosen]
            assert len(basis) <= h
        for p in primes:
            assert len(basis) == rank(actual, p)
            if basis:
                assert rank(tr(basis), p) == len(basis)
        if basis:
            allcols = tr(basis+tr(actual))
            assert len(columns(allcols, range(len(allcols[0])), m)[0]) == len(basis)
    stats["accepted"] += 1
    stats["positive_defect"] += int(h > 0)
    stats["composite"] += int(m not in primes)


def main():
    assert __debug__
    rng = Random(37213)
    stats = Counter()
    rings = ((3, [3]), (9, [3]), (15, [3, 5]), (49, [7]), (101, [101]))
    for t, b, (m, primes) in product((2, 3, 5, 7), (1, 2), rings):
        n = t*b
        for case in range(6):
            if case < 2:
                a = eye(n)
                for i in range(case*n):
                    if i % 3 == 0:
                        a[i][i] = m
            else:
                a = [[2*rng.randrange(-m, m)+int(i == j) for j in range(n)] for i in range(n)]
            try:
                small(t, b, m, primes, a, stats)
            except Nonunit:
                assert m not in primes
                stats["nonunit"] += 1
                for p in primes:
                    small(t, b, p, [p], a, stats)
    assert all(stats[k] for k in ("positive_defect", "short", "nonunit", "composite"))
    print("Streamed inverse and image checks", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
