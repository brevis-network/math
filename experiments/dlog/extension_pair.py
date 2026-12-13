"""The paired signed-ball algorithm in a polynomial basis over F_p.

This optional supplement replaces one prime-field scalar evaluation with a
streamed interpolation in a small quotient ring. It reuses the same positive
and negative frequency evaluators as paired.py. The tested small fields take
the exact short-y branch; the conservative long-interval formula is huge.
"""

from collections import Counter
from dataclasses import replace
from functools import lru_cache
from math import isqrt

from ball import Shape, ball_size, ceil_sqrt_ratio
from digit_arithmetic import Lift, prefix_boxes, trial_prime
from dlog import ceil_log2
from extension import one, power, recover, times
from paired import PairedLog


def shape_for(q):
    """Asymptotically d ~ 2 sqrt(n/log2(n)), rounded to an even digit count."""
    n = ceil_log2(q)
    d = min(n-n % 2, 2*ceil_sqrt_ratio(n, max(1, ceil_log2(n))))
    if q == 4:
        return Shape(1, 2, 2)
    return replace(Shape.default(q), digits=d)


class ExtensionPair(PairedLog):
    """Share the per-prime transformation and both frequency algorithms."""

    def __init__(self, p, rule, g, h, *, integer=False):
        m = len(rule)
        if p < 2 or (p <= 10**6 and not trial_prime(p)):
            raise ValueError("p must be prime")
        if (not m or len(g) != m or len(h) != m or not any(g) or not any(h)
                or not all(0 <= c < p for seq in (rule, g, h) for c in seq)):
            raise ValueError("expected canonical vectors and two nonzero field elements")
        self.p, self.q, self.rule = p, p**m, tuple(rule)
        self.g, self.h = tuple(g), tuple(h)
        self.unit = one(m)
        self.n = ceil_log2(self.q)
        self.integer, self.use_gaussians = integer, False
        self.stats, self.trace = Counter(), []
        self.gg = power(self.g, self.q, self.rule, self.q)
        if self.q >= 4:
            self.shape = shape_for(self.q)
            self.shape.check(self.q)
            d = self.shape.digits
            self.by = 1 << ((self.n+d-1)//d)
            self.boxes = tuple(prefix_boxes(self.q-1, self.by, d))
        self._cached = lru_cache(maxsize=512)(self._one_frequency)

    def g_power(self, x):
        return power(self.g, x % (self.q-1), self.rule, self.p)

    def lifted_power(self, x):
        return power(self.gg, x % (self.q-1), self.rule, self.q)

    def data(self, center, k, W, h):
        xs = [self.shape.base**j for j in range(k)]
        ys = [self.by**j for j in range(self.shape.digits)]
        inverse = power(power(h, self.q, self.rule, self.q), self.q-2,
                        self.rule, self.q)
        offset = times(self.lifted_power(center-W*sum(xs)), inverse, self.rule, self.q)
        u = tuple(tuple(self.lifted_power(x*y) for y in ys) for x in xs)
        v = tuple(power(offset, y, self.rule, self.q) for y in ys)
        return Lift(u, v)

    def query(self, center, k, N, h):
        shape = self.shape
        if not (0 <= k <= shape.a and 0 <= N <= shape.budget):
            raise ValueError("query outside the promised ball")
        self.stats["queries"] += 1
        if not k or not N:
            return int(self.g_power(center) == h)
        W = isqrt(N)
        data = self.data(center, k, W, h)
        # The enclosing cube only bounds the degree and the coefficient
        # height. Every interpolation node evaluates the original ball.
        enclosing = tuple(((0, 2*W+1),)*k + box for box in self.boxes)

        def scalar(_n, point, _box, r, _stats):
            return self.prime_residue(point, N, W, r)

        value = -recover(self.p, self.q, data, self.rule, enclosing, self.stats, scalar) % self.q
        if value > ball_size(k, N):
            raise ArithmeticError("count exceeds ball size")
        self.trace.append((center, k, N, h, value))
        return value

    def witness(self, center, k, N, h):
        if not self.query(center, k, N, h):
            return None
        while k:
            k -= 1
            bound = isqrt(N)
            for x in range(-bound, bound+1):
                offset = center+x*self.shape.base**k
                if self.query(offset, k, N-x*x, h):
                    center, N = offset, N-x*x
                    break
            else:
                raise ArithmeticError("positive count with no witness")
        if self.g_power(center) != h:
            raise ArithmeticError("inconsistent witness")
        return center

    def order(self):
        a, base = self.shape.a, self.shape.base
        for i in range(1, min(self.q-1, 4*a*base)+1):
            if self.g_power(i) == self.unit:
                return i
        upper = max(4*a*base, (self.q-1)//base**a+1)
        best = self.q-1
        for k in range(1, a+1):
            for t in range(4*a, upper+1):
                z = self.witness(t*base**k, k, self.shape.budget, self.unit)
                if z is not None:
                    if z <= 0:
                        raise ArithmeticError("expected a positive order multiple")
                    best = min(best, z)
        return best

    def solve(self):
        if self.q < 4:
            return next((i for i in range(self.q-1) if self.g_power(i) == self.h), None)
        shape = self.shape
        for start in range(0, self.q-1, shape.base**shape.a):
            z = self.witness(start, shape.a, shape.budget, self.h)
            if z is not None:
                self.stats["negative_witness"] += z < 0
                ans = z % self.order()
                if self.g_power(ans) != self.h:
                    raise ArithmeticError("inconsistent exponent")
                return ans
        return None


if __name__ == "__main__":
    for p, rule, g, h in [(2, (1, 1), (0, 1), (1, 1)),
                           (2, (1, 1), (1, 0), (0, 1)),
                           (3, (2, 0), (0, 1), (2, 0))]:
        solver = ExtensionPair(p, rule, g, h)
        print("field", solver.q, "rule", rule, "g", g, "h", h, "least", solver.solve())
        print("nontrivial ball queries", solver.trace)
        print(dict(solver.stats))
