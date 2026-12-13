"""Cross-checks for the integer-only rounding and streaming reference path."""

from collections import Counter
from itertools import product
from math import prod
import random
import unittest

from flint import acb, arb, ctx, fmpq as Q

from audit_small import direct_lift
from digit_arithmetic import prefix_boxes
from dlog import (
    PrimeLog, Precision, fixed_mask, lift_height, moduli,
    positive_log_table, prime_residue, sparse_levels, windows,
)
from dyadic import gaussian_fixed, inverse_sqrt, pi_fixed, round_ratio, rounded_shift, unit_fixed
from theta_lattice import fractional


class ScalarTests(unittest.TestCase):
    def test_signed_dyadic_rounding(self):
        for n in range(-100, 101):
            for bits in range(8):
                exact = int((Q(n, 1 << bits) + Q(1, 2)).floor())
                self.assertEqual(rounded_shift(n, bits), exact)
                self.assertEqual(round_ratio(n, 1 << bits), exact)

    def test_elementary_functions(self):
        rng = random.Random(742)
        for bits in (1, 2, 7, 32, 128, 512, 2048):
            with self.subTest(bits=bits), ctx.workprec(bits+128):
                scale = 1 << bits
                self.assertLess(abs(pi_fixed(bits) - arb.pi()*scale), 1)
                arguments = [Q(0), Q(1, 7), Q(bits), Q(100*bits)]
                arguments.extend(Q(rng.randint(1, 10**5), 10**5) for _ in range(5))
                for w in arguments:
                    err = abs(gaussian_fixed(w, bits) - (-arb.pi()*arb(w)).exp() * scale)
                    self.assertLess(err, 1)
                    if w:
                        approx = inverse_sqrt(w, bits)
                        self.assertLessEqual(w*approx**2, scale**2)
                        self.assertGreater(w*(approx+1)**2, scale**2)
                phases = [Q(i, 8) for i in range(-8, 9)]
                phases += [Q(2**500+1, 7), Q(-7, 1001), Q(1, 2**100), Q(-1, 3)]
                for phase in phases:
                    x, y = unit_fixed(phase, bits)
                    target = acb(2*fractional(phase)).exp_pi_i() * scale
                    self.assertLess(abs(acb(x, y) - target), 1)

    def test_binary_mask_in_the_proof_range(self):
        m = 192
        mesh, mask = fixed_mask(m)
        k = mesh**2
        self.assertEqual(sum(mask[1::2]), 1)
        self.assertEqual(sum(mask[::2]), 1)
        with ctx.workprec(4*m+100):
            factor = 2 / (mesh * arb(3).sqrt())
            discrepancy = arb(0)
            for u, w in enumerate(mask, -k):
                target = factor * (-arb.pi() * arb(Q(u*u, 3*k))).exp()
                discrepancy += abs(arb(w) - target)
                self.assertLessEqual(w.q, 1 << (4*m+2))
            discrepancy += factor * 3 / arb.pi() * (-arb.pi() * k / 3).exp()
            self.assertLess(discrepancy, Q(5, 1 << (3*m)))


class StreamTests(unittest.TestCase):
    def test_log_table(self):
        for r in (3, 5, 7, 13, 17, 29, 47, 83, 101, 233):
            wanted = [1, 2, r-1, 2*r+1]
            w, logs = positive_log_table(r, wanted)
            self.assertEqual({pow(w, j, r) for j in range(r-1)}, set(range(1, r)))
            self.assertEqual(set(logs), {x % r for x in wanted})
            for x, j in logs.items():
                self.assertEqual(pow(w, j, r), x)

    def test_sparse_budget_and_short_axes(self):
        params = Precision(64, 4)
        box = ((2, 4), (0, 512), (0, 2**48), (77, 78))
        actual = set(sparse_levels(box, params))
        cost = lambda j: 0 if not j else params.first << j
        expected = {(0, i, j, 0) for i, j in product(range(7), repeat=2)
                    if cost(i)+cost(j) <= params.budget}
        self.assertEqual(actual, expected)
        self.assertEqual(tuple(windows(2, 4, 1, params)), ())
        self.assertEqual(len(tuple(windows(2, 4, 0, params))), 2)

    def test_prime_stream_on_every_prefix(self):
        obj = PrimeLog(7, 2, 4)
        for stop in range(1, obj.p):
            boxes = tuple(x+y for x, y in product(
                prefix_boxes(stop, obj.base, obj.d),
                prefix_boxes(obj.p - 1, obj.base, obj.d)))
            reference = sum(direct_lift(7, 2, 4, obj.base, obj.d, stop))
            height = lift_height(obj.lift, boxes)
            self.assertLessEqual(reference, 1 << height)
            primes = tuple(moduli(7, obj.lift.bases(), height))
            self.assertGreater(prod(primes), 4*reference)
            self.assertLessEqual(len(primes), height + 3)
            for r in primes:
                actual = prime_residue(3, obj.lift, boxes, r, Counter())
                self.assertEqual(actual, reference % r)

    def test_least_exponent_or_nonmembership(self):
        for p, g, h, correct in (
            (2, 1, 1, 0), (3, 2, 2, 1), (5, 2, 3, 3), (7, 2, 4, 2),
            (7, 2, 3, None), (7, 1, 1, 0),
        ):
            with self.subTest(p=p, g=g, h=h):
                engine = PrimeLog(p, g, h)
                self.assertEqual(engine.solve(), correct)
                for stop, residue, number in engine.trace:
                    self.assertEqual(number, sum(pow(g, j, p) == h for j in range(stop)))
                    self.assertEqual(residue, -number % p)


if __name__ == "__main__":
    unittest.main()
