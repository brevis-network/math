"""Finite integer checks for balanced radix digits and weighted norm shells.

Run with python3. The data are fixed. No curve arithmetic is involved.
"""

from collections import defaultdict
from itertools import product
from math import isqrt


def balanced(v, beta, k):
    h = beta // 2
    digits = []
    for _ in range(k):
        v, rem = divmod(v + h, beta)
        digits.append(rem - h)
    assert v == 0
    return tuple(digits)


def cost(x):
    return sum(t*t for t in x)


def check_carries(x, y, beta):
    # An alternative expansion differs by integer carries with zero ends.
    diff = [b-a for a, b in zip(x, y)]
    carries = [0]
    for d in diff:
        t, rem = divmod(d + carries[-1], beta)
        assert rem == 0
        carries.append(t)
    assert carries[-1] == 0
    jumps = [b-a for a, b in zip(carries, carries[1:])]
    assert cost(diff) == (beta-1)**2 * cost(carries) + beta * cost(jumps)
    lower = cost(diff) - (beta-1)*sum(map(abs, diff))
    assert cost(y) - cost(x) >= lower >= sum(map(abs, jumps)) >= 2


def check_axes(rows, radius, p):
    # A fixed nonzero weight at this integer. All representatives carry it.
    def value(part):
        return (p-1)*len(part) % p

    assert value(rows)
    prefix = []
    for j in range(len(rows[0])):
        pieces = {t: [] for t in range(-radius, radius+1)}
        for row in rows:
            pieces[row[j]].append(row)
        assert sum(map(value, pieces.values())) % p == value(rows)
        choices = [t for t, part in pieces.items() if value(part)]
        assert choices
        prefix.append(choices[0])
        rows = pieces[prefix[-1]]
    assert rows == [tuple(prefix)]


def check_ball(beta, a, k, counts):
    assert beta >= 3 and beta % 2 == 1 and 0 < k < a
    n = a*(beta//2)**2
    radius = isqrt(n)
    powers = [beta**j for j in range(k)]
    half = (beta**k-1)//2
    bound = isqrt(n*cost(powers))
    shells = defaultdict(lambda: defaultdict(list))
    for row in product(range(-radius, radius+1), repeat=k):
        s = cost(row)
        if s <= n:
            v = sum(x*w for x, w in zip(row, powers))
            assert abs(v) <= bound
            shells[v][s].append(row)
            counts["vectors"] += 1

    for v in range(-half, half+1):
        x = balanced(v, beta, k)
        levels = shells[v]
        assert all(abs(t) <= beta//2 for t in x)
        assert cost(x) == min(levels) <= n
        assert levels[cost(x)] == [x]
        counts["minima"] += 1
        for s, rows in levels.items():
            if s != cost(x):
                for y in rows:
                    check_carries(x, y, beta)
                    counts["alternatives"] += 1
            for p in (2, 3, 5, 7):
                if len(rows) % p:
                    check_axes(rows, radius, p)
                    counts["axis paths"] += 1
                else:
                    assert s > cost(x)
                    counts["cancellations"] += 1

    # Explicit failures of uniqueness on larger shells in characteristics 2, 3.
    if (beta, a, k) == (3, 7, 3):
        assert shells[-5][5] == [(-2, -1, 0), (1, -2, 0)]
        assert shells[-5][3] == [(1, 1, -1)]
        counts["witnesses"] += 1
    if (beta, a, k) == (3, 8, 4):
        assert shells[-14][6] == [(-2, -1, -1, 0), (1, -2, -1, 0),
                                  (1, 1, -2, 0)]
        assert shells[-14][4] == [(1, 1, 1, -1)]
        counts["witnesses"] += 1
    return bound, {v for v in range(-half, half+1) if v in shells}


def test_moduli(beta, a):
    lo, hi = 8*a*beta+1, beta**a-1
    if hi <= 2200:
        return range(lo, hi+1)
    # Include both sides of changes in k and in nearest-integer rounding.
    sample = {lo, hi}
    for j in range(1, a):
        step = beta**j
        for delta in (-1, 0, 1, step//2, step//2+1):
            sample.add(8*a*step + delta)
    return sorted(r for r in sample if lo <= r <= hi)


def check_centers(beta, a, counts):
    balls = {}
    for r in test_moduli(beta, a):
        k = max(j for j in range(1, a) if 8*a*beta**j <= r)
        if k not in balls:
            balls[k] = check_ball(beta, a, k, counts)
        bound, covered = balls[k]
        step = beta**k
        assert 8*a*step <= r < 8*a*beta*step
        # u=r tests the multiple of r. All smaller u test residue classes.
        for u in range(r+1):
            A = (u+step//2)//step
            center = A*step
            assert 0 <= A <= 8*a*beta+1
            assert u-center in covered
            assert u-r < center-bound <= u <= center+bound < u+r
            if u == r:
                assert A >= 4*a
                counts["moduli"] += 1
        counts["residues"] += r
    counts["balls"] += len(balls)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked")
    counts = defaultdict(int)
    for beta, a in ((3, 5), (3, 6), (3, 7), (3, 8), (3, 10),
                    (5, 4), (5, 6), (7, 5), (9, 5), (11, 4)):
        check_centers(beta, a, counts)
    assert counts["witnesses"] == 2 and counts["cancellations"] > 0
    print("Balanced radix checks", dict(sorted(counts.items())))
    print("Nonminimal cancellations at base 3: 2 rows for (-5, 5), "
          "3 rows for (-14, 6) as (offset, squared norm)")


if __name__ == "__main__":
    main()
