"""Independent checks for signed balls, interpolation and the exact order."""

from collections import Counter
from itertools import product
from math import isqrt, prod
import unittest

from flint import acb, ctx, fmpq as Q

from ball import (
    BallLog, Shape, SamplePlan, ball_size, ball_frequency, lift_height, order_from_queries,
    recover_witness, sample_nodes, shifted_lift,
)
from digit_arithmetic import digits_of
from theta_lattice import dot


def vectors(k, N):
    bound = isqrt(N)
    for x in product(range(-bound, bound+1), repeat=k):
        if dot(x, x) <= N:
            yield x


def literal_count(g, p, B, center, k, N, h):
    return sum(pow(g, center + sum(v*B**j for j, v in enumerate(x)), p) == h
               for x in vectors(k, N))


def literal_lift(instance, center, k, N, h):
    B = instance.shape.base
    W = isqrt(N)
    p, g, d = instance.p, instance.g, instance.shape.digits
    lift = shifted_lift(p, g, h, instance.shape, instance.by, center, k, W)
    total = 0
    for x in vectors(k, N):
        exponent = center + sum(v*B**j for j, v in enumerate(x))
        for j in range(p-1):
            y = digits_of(j, instance.by, d)
            v = prod(x0**y0 for x0, y0 in zip(lift.v, y))
            for val, row in zip(x, lift.u):
                v *= prod(t**((val+W)*u) for t, u in zip(row, y))
            if v % p != pow(pow(g, exponent, p)*pow(h, -1, p), j, p):
                raise AssertionError("the signed shift did not cancel")
            total += v
    if total > 1 << lift_height(lift, N, W, instance.boxes):
        raise AssertionError("height underestimate")
    return total


class BallTests(unittest.TestCase):
    def test_counts_and_duplicate_representations(self):
        for k in range(5):
            for N in range(10):
                self.assertEqual(ball_size(k, N), sum(1 for _ in vectors(k, N)))
        self.assertEqual(literal_count(2, 131, 2, 0, 2, 5, 1), 3)
        with self.assertRaises(ValueError):
            Shape(2, 2, 1).check(7)

    def test_negative_exponent_and_order(self):
        for p, g, h, shape in [(131, 4, 33, Shape(1, 2, 2)),
                                (257, pow(3, 8, 257), pow(3, -8, 257), Shape(1, 2, 2)),
                                (103, 5, 91, Shape(2, 3, 3))]:
            shape.check(p)

            def query(C, k, N, target):
                return literal_count(g, p, shape.base, C, k, N, target)

            def witness(C, k, N, target):
                return recover_witness(query, g, p, target, C, k, N, shape.base)

            order = order_from_queries(witness, p, g, shape)
            self.assertEqual(order, next(i for i in range(1, p) if pow(g, i, p) == 1))
            if pow(g, -1, p) == h:
                val = witness(0, shape.a, shape.budget, h)
                self.assertEqual(val, -1)
                self.assertEqual(val % order, order-1)

    def test_signed_lift_and_height(self):
        for p, g, h in [(7, 2, 3), (11, 2, 7), (17, 3, 4)]:
            v = BallLog(p, g, h)
            k = v.shape.a
            for N in (0, 1, 2, 5):
                for center in (-p, -1, 0, p+1):
                    z = literal_lift(v, center, k, N, h)
                    self.assertEqual(-z % p, literal_count(g, p, v.shape.base, center, k, N, h) % p)

    def test_lagrange_identity_at_actual_dyadic_nodes(self):
        for N in range(4):
            b = 6
            shape = SamplePlan.make(N, b)
            self.assertGreaterEqual(3*shape.start**2, 2*N+3+45*b+2*b*N)
            x, w = sample_nodes(N, b, False)
            for j in range(N+1):
                self.assertEqual(sum(z**j*a for z, a in zip(x, w)), 1)
            self.assertTrue(all(x[i] > x[i+1] for i in range(N)))

    def test_nontrivial_frequencies(self):
        a = ((Q(2, 7),), (Q(1, 4),))
        c = (Q(3, 8),)
        with ctx.workprec(360):
            for k, N, lo, hi, gaussian in [(1, 1, 1, 4, True), (1, 2, 0, 7, False),
                                             (2, 2, 0, 4, False)]:
                re, im = ball_frequency(a[:k], c, ((lo, hi),), N, 7, Counter(),
                                        use_gaussians=gaussian)
                ref = sum(acb(2*(sum(a[i][0]*u for i, u in enumerate(x))+c[0])*y).exp_pi_i()
                          for x in vectors(k, N) for y in range(lo, hi))
                out = acb(Q(re, 1 << 170), Q(im, 1 << 170))
                self.assertLess(abs(ref-out), Q(1, 1 << 140))

    def test_queries_and_complete_search(self):
        for p, g, h, x in [(2, 1, 1, 0), (3, 1, 2, None), (5, 2, 3, 3), (7, 2, 4, 2),
                            (7, 2, 3, None)]:
            instance = BallLog(p, g, h)
            self.assertEqual(instance.solve(), x)
            for c, k, N, target, count in instance.trace:
                self.assertEqual(count, literal_count(g, p, instance.shape.base, c, k, N, target))

    def test_fully_integer_samples(self):
        integer = BallLog(5, 2, 3, integer=True)
        self.assertEqual(integer.solve(), 3)
        self.assertEqual(integer.stats["frequencies"], 22)
        self.assertEqual(integer.stats["nodes"], 44)


if __name__ == "__main__":
    unittest.main()
