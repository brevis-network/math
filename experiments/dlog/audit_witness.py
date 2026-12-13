"""Exercise the signed search beyond the tiny fields used in lattice runs.

The test keeps the actual recovery, membership, and order-query loops.
A literal modular counter replaces the analytic subroutine. The test
uses the full radius even for the small bases here.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import isqrt
from random import Random

from ball import BallLog, Shape, ball_size, shifted_lift


@dataclass(frozen=True)
class FullRadius(Shape):
    @property
    def budget(self):
        return self.a*self.base**2


@lru_cache(maxsize=256)
def points(k, radius2):
    bound = isqrt(radius2)
    return tuple(x for x in product(range(-bound, bound+1), repeat=k)
                 if sum(u*u for u in x) <= radius2)


class LiteralSearch(BallLog):
    def __init__(self, p, g, shape):
        super().__init__(p, g, 1, shape=shape)
        self.counts = {}
        self.negative = 0
        self.total = 0

    def query(self, center, k, N, h):
        self.total += 1
        if not (0 <= k <= self.shape.a and 0 <= N <= self.shape.budget):
            raise AssertionError("out-of-range subproblem")
        if (k, N) not in self.counts:
            powers = tuple(self.shape.base**i for i in range(k))
            def value(x):
                return pow(self.g, sum(t*q for t, q in zip(x, powers)), self.p)
            self.counts[k, N] = Counter(map(value, points(k, N)))
        return self.counts[k, N][pow(self.g, -center, self.p)*h % self.p]

    def witness(self, center, k, N, h):
        w = super().witness(center, k, N, h)
        if w is not None and w < 0:
            self.negative += 1
        return w


def check_lift(search, rng):
    p, g, shape, B = search.p, search.g, search.shape, search.by
    k = rng.randint(1, shape.a)
    N = rng.randint(0, shape.budget)
    center = rng.randint(-2*p, 2*p)
    target = rng.randint(1, p-1)
    width = shape.a*shape.base
    lift = shifted_lift(p, g, target, shape, B, center, k, width)
    if len(lift.v) != 2 or B*B < p:
        raise AssertionError("this independent check uses two filter digits")
    total = 0
    for x in points(k, N):
        u, v = lift.v
        for t, (a, b) in zip(x, lift.u, strict=True):
            u = u*pow(a, t+width, p) % p
            v = v*pow(b, t+width, p) % p
        total += sum(pow(u, j % B, p)*pow(v, j//B, p) for j in range(p-1))
    if -total % p != search.query(center, k, N, target):
        raise AssertionError("signed lift disagrees with the literal count")


def check(p, a, base, rng):
    shape = FullRadius(a, base, 2)
    shape.check(p)
    size = ball_size(a, shape.budget)
    if len(points(a, shape.budget)) != size:
        raise AssertionError("cardinality mismatch")
    stats = Counter()
    for g in range(1, p):
        search = LiteralSearch(p, g, shape)
        check_lift(search, rng)
        true = {}
        for j in range(p-1):
            true.setdefault(pow(g, j, p), j)
        for h in range(1, p):
            search.h = h
            answer = search.solve()
            if answer != true.get(h):
                raise AssertionError((p, g, h, answer, true.get(h)))
        stats.update(cases=p-1, lifts=1, soluble=len(true),
                     negative=search.negative, calls=search.total)
    print(f"p={p}, a={a}, B={base}, size={size}", dict(stats))
    return stats


def main():
    rng = Random(127)
    total = Counter()
    for case in ((67, 2, 3), (101, 2, 3), (113, 2, 4), (181, 3, 2), (257, 3, 2)):
        total.update(check(*case, rng))
    if total["cases"] != 124836 or total["lifts"] != 714 or not total["negative"]:
        raise AssertionError("incomplete witness coverage")
    print("All literal search checks passed", dict(total))


if __name__ == "__main__":
    main()
