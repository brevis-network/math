"""Finite identities and an independent test of the linear shell precision."""

import argparse
from collections import Counter
from itertools import product
from math import isqrt, prod
import unittest

from flint import acb, arb, ctx, fmpq as Q

from ball import SamplePlan, ball_size
from linear_shell import (LinearBallLog, LinearPlan, linear_frequency,
                          linear_nodes, powers_of_two_quotient, weight_numerators)
from test_ball import vectors


def moment(nodes, j):
    """Lagrange interpolation at one for X^(m-1+j), m=len(nodes)."""
    return sum(x**(len(nodes)-1+j)*prod((1-y)/(x-y) for y in nodes if y != x)
               for x in nodes)


def compare(N, k, b, lo=1, hi=2, *, integer=False, gaussian=False):
    matrix = tuple((Q(3+i, 11+2*i),) for i in range(k))
    c = (Q(2, 13),)
    stats = Counter()
    a, z = linear_frequency(matrix, c, ((lo, hi),), N, b, stats,
                             integer=integer, use_gaussians=gaussian)
    with ctx.workprec(32*b+128):
        ref = sum((acb(2*(c[0]+sum(row[0]*j for row, j in zip(matrix, x)))*y).exp_pi_i()
                   for x in vectors(k, N) for y in range(lo, hi)), acb(0))
        scale = 1 << (24*b+2)
        value = acb(Q(a, scale), Q(z, scale))
        gap = abs(value-ref)
        if not gap < Q(1, 1 << (20*b)):
            raise AssertionError((N, k, ref, value, gap))
        return gap, stats


class LinearTests(unittest.TestCase):
    def test_recurrence_and_moment(self):
        nodes = (Q(1, 60), Q(3, 100), Q(7, 200), Q(1, 25), Q(11, 250))
        rho = max(nodes)
        for m in range(1, len(nodes)+1):
            xs = nodes[:m]
            self.assertEqual(moment(xs, 0), 1)
            for j in range(1, 12):
                got = moment(xs, j)
                self.assertTrue(0 <= got <= (m*rho)**j)
                if m == 1:
                    self.assertEqual(got, xs[0]**j)
                    continue
                for i, x in enumerate(xs):
                    val = ((1-x)*moment(xs[:i]+xs[i+1:], j)+x*moment(xs, j-1))
                    self.assertEqual(got, val)

    def test_growth_from_ball(self):
        for k, N, j in product(range(6), range(15), range(7)):
            self.assertLessEqual(ball_size(k, N+j), ball_size(k, N)*(2*k+1)**j)

    def test_node_grid_and_rounded_weights(self):
        with ctx.workprec(2600):
            for b, N in ((4, 0), (6, 1), (7, 4)):
                plan = LinearPlan.make(N, b)
                X, W = linear_nodes(N, b)
                scale = 1 << (plan.precision+4)
                for j, x in enumerate(X):
                    ref = (-arb.pi()*plan.rate(j)**2).exp()
                    self.assertLess(abs(Q(x, scale)-ref), Q(1, scale))
                    num = prod(Q(scale-y, x-y) for y in X if x != y)
                    self.assertLessEqual(abs(Q(W[j], 1 << plan.weight_bits)-num),
                                         Q(1, 2 << plan.weight_bits))
        self.assertEqual(tuple(weight_numerators((1,), 2, 8)), (256,))
        self.assertEqual(powers_of_two_quotient(Q(-3, 4), 5), -24)
        with self.assertRaises(ArithmeticError):
            powers_of_two_quotient(Q(1, 3), 8)

    def test_scalar_and_composed(self):
        for k, N, integer, gaussian in ((1, 0, False, False), (1, 1, True, False),
                                        (1, 1, False, True), (2, 3, False, False)):
            _, stats = compare(N, k, 7, 0, 3, integer=integer, gaussian=gaussian)
            self.assertEqual(stats["nodes"], N+1)
            self.assertEqual(stats["theta"], 3*(N+1))

    def test_solution_and_nonmember(self):
        for p, g, h, expected in ((5, 2, 3, 3), (7, 2, 4, 2), (7, 2, 3, None)):
            self.assertEqual(LinearBallLog(p, g, h).solve(), expected)

    def test_parameter_bounds(self):
        for b in range(4, 90):
            for N in (0, 1, 20, 70, 1101, (1 << (2*b))-1):
                if N+1 > 1 << (2*b):
                    with self.assertRaises(ValueError):
                        LinearPlan.make(N, b)
                    continue
                p = LinearPlan.make(N, b)
                self.assertLessEqual(p.start**2+3, 11*b)
                self.assertGreaterEqual(p.start**2, 7*b)
                self.assertLess(p.precision, SamplePlan.make(N, b).precision)
                self.assertLess(p.rate(N)**2, p.start**2+3)


def large_radius(n, bits):
    if n < 1 or ball_size(1, n) >= 1 << (bits-2):
        raise ValueError("choose an admissible test ball")
    gap, stats = compare(n, 1, bits)
    print("k=1, radius squared", n, "points", 2*isqrt(n)+1, "b", bits)
    print("Old sampling precision", SamplePlan.make(n, bits).precision)
    print("Linear sampling precision", LinearPlan.make(n, bits).precision)
    print("Distance to direct summation", gap.str(8), dict(stats))


if __name__ == "__main__":
    import sys
    if "--radius2" in sys.argv:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--radius2", type=int, required=True)
        parser.add_argument("--bits", type=int, default=10)
        args = parser.parse_args()
        large_radius(args.radius2, args.bits)
    else:
        unittest.main()
