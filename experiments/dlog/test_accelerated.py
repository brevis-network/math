"""Checks for the arbitrary-dimensional continuous construction."""

import unittest
from collections import Counter
from itertools import islice

from flint import acb, arb, ctx, fmpq as Q

from accelerated import (
    Axis, ContinuousPrimeLog, accelerated_digits, axis_choices, continuous_axes,
    contribution, groups, leaves, proof_degree,
)
from audit_continuous import integrate
from dlog import Precision
from theta_lattice import fractional, geometry, transformed_points


def quadratic(a, u):
    v = (Q(1),)+tuple(u)
    return sum(x*y*a[i][j] for i, x in enumerate(v) for j, y in enumerate(v))


def sample_axes(axes, u):
    it = iter(u)
    centers, penalty = [], Q(0)
    for axis in axes:
        v = tuple(lo+(hi-lo)*next(it) for lo, hi in axis.spans)
        centers.append(axis.reference + (axis.width*axis.direction*v[0] if v else 0))
        if axis.fine:
            penalty += sum(v)**2/3
    return tuple(centers), penalty


class ContinuousProgramTests(unittest.TestCase):
    def test_dimension_and_schedule(self):
        for n in range(2, 320):
            d = accelerated_digits(n)
            self.assertTrue(1 <= d <= n)
            self.assertLess((d-1)**2 * 3*(n-1).bit_length(), 8*n)
            if d < n:
                self.assertGreaterEqual(d*d * 3*(n-1).bit_length(), 8*n)
        params = Precision(36, 2)
        data = tuple(continuous_axes(0, (1 << 39)+5, params))
        self.assertEqual(len(data[0].spans), 1)
        self.assertTrue(all(a.budget <= 1024*params.lam for a in data))
        finest = min(a.width for a in data)
        A = 1 << ((params.width_bits+1)//2)
        self.assertTrue(Q(1, 4*A) < finest <= Q(1, 2*A))
        self.assertEqual(len(tuple(axis_choices((0, 5), params))), 5)
        subset = tuple(islice(groups(((1, 3), (2, (1 << 20)+2)), params), 30))
        self.assertEqual(len(subset), 30)
        self.assertTrue(all(not x.spans and y.spans for x, y in subset))

    def test_quadratic_against_shifted_lattice(self):
        # Compare at nonintegral interior positions. Re-enumerate the shifted
        # lattice in a larger sphere and compare exact norms and phases.
        def coarse(width, a):
            return Axis(Q(width), Q(a), ((0, 1),), 1)

        def fine(width, a, direction, offset):
            return Axis(Q(width), Q(a), ((offset, offset+1), (0, 1)), direction, -1)

        tests = [
            (((Q(0),),), (Q(1, 4),), (coarse(1, 0), fine(2, 0, -1, 1))),
            (((Q(0),),), (Q(1, 2),), (coarse(3, 1), coarse(2, 0))),
            (((Q(1, 3),),), (Q(1, 2),), (fine(4, 1, 1, 0), coarse(1, 1))),
            (((Q(1, 3),),), (Q(1, 2),), (coarse(4, 0), fine(Q(1, 2), 1, -1, 0))),
            (((Q(2, 7), Q(1, 4)), (Q(1, 5), Q(1, 3))), (Q(1, 4), Q(2, 3)),
             (fine(2, 1, -1, 0), Axis(Q(1, 3), Q(1)), coarse(1, 0), Axis(Q(2), Q(1)))),
        ]
        tested, splits = 0, set()
        for matrix, c, axes in tests:
            m = sum(len(a.spans) for a in axes)
            widths = tuple(a.width for a in axes)
            data = geometry(matrix, widths)
            splits.add(data.k)
            chunks = list(leaves(matrix, c, axes, 2))
            self.assertGreater(len(chunks), 0)
            for choice in (0, 1, 2):
                u = tuple(Q((j+2*choice) % 5, 5) for j in range(m))
                centers, penalty = sample_axes(axes, u)
                points = Counter((w, fractional(phi)) for w, phi in
                                 transformed_points(data, c, widths, centers, 20))
                for leaf in chunks:
                    w = -quadratic(leaf.real, u) - penalty
                    phi = fractional(leaf.phase + quadratic(leaf.imag, u)/2)
                    self.assertGreater(points[(w, phi)], 0)
                    points[(w, phi)] -= 1
                    tested += 1
        self.assertTrue({0, 1, 2}.issubset(splits))
        self.assertGreater(tested, 15)

    def test_modular_contribution_against_interval(self):
        params = Precision(6, 2)
        items = continuous_axes(0, 4, params)
        a, b = next(items), next(items)
        constant = Axis(Q(1), Q(0))
        for axes in ((a, constant), (a, a), (a, b), (b, b)):
            leaf = next(leaves(((Q(1, 3),),), (Q(1, 2),), axes, Q(2)))
            with ctx.workprec(1024):
                reference, _ = integrate(leaf.real, leaf.imag)
                reference *= leaf.sign*acb(2*leaf.phase).exp_pi_i()/arb(leaf.den).sqrt()
                height = sum(abs(v) for form in (leaf.real, leaf.imag)
                             for row in form for v in row)
                degree = max(96, int((24*height).ceil()))
                re, im = contribution(leaf, degree, 152, 80)
                result = acb(Q(re, 1 << 80), Q(im, 1 << 80))
                self.assertLess(abs(reference-result), Q(1, 1 << 55))
                self.assertGreaterEqual(proof_degree(leaf, params.lam), degree)

    def test_full_small_search(self):
        for p, g, h, answer in [(2, 1, 1, 0), (5, 2, 3, 3), (7, 2, 3, None), (7, 2, 4, 2)]:
            instance = ContinuousPrimeLog(p, g, h)
            self.assertEqual(instance.solve(), answer)
            if p > 2:
                self.assertGreater(instance.stats["short_boxes"], 0)
                self.assertFalse(instance.stats["continuous_boxes"])


if __name__ == "__main__":
    unittest.main()
