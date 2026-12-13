"""Regression tests for uniform integral cells and block prefix searches."""

from collections import Counter
from itertools import islice, product
from math import isqrt
import unittest

from flint import acb, arb, ctx, fmpq as Q

from continuous_prefix import (
    ContinuousBlockLog, accelerated_digits, axis_choices, continuous_axes,
    contribution, groups, leaves, positive_indices, proof_degree, slab_width,
    subdivide,
)
from audit_prefix import count_schedule
from digit_arithmetic import prefix_boxes
from dlog import Precision, ceil_log2
from extension_block import batches, plan
from test_extension import field_power_table, literal_scalar


class CellTests(unittest.TestCase):
    def test_dimensions_and_width(self):
        for n in range(1, 1025):
            d = accelerated_digits(n)
            denom = 3*max(1, ceil_log2(n))
            self.assertTrue(1 <= d <= n)
            self.assertLess((d-1)**2*denom, 8*n)
            if d < n:
                self.assertGreaterEqual(d*d*denom, 8*n)
            params = Precision(n+2, 2*d)
            step = slab_width(params)
            self.assertGreaterEqual(step, 1)
            self.assertLessEqual(4*d*step*step, params.lam)
            self.assertGreater(4*d*(step+1)**2, params.lam)
            self.assertLessEqual((1024*params.lam)//step**2, 8192*params.dimension)

    def test_joint_indices_and_pruning(self):
        for size in range(6):
            for limit in (0, 1, 2, 5, 11, 19, 29):
                expected = [v for v in product(range(1, 1+isqrt(limit)), repeat=size)
                            if sum(x*x for x in v) <= limit]
                stats = Counter()
                self.assertEqual(list(positive_indices(size, limit, stats)), expected)
                prefixes = sum(len({v[:k] for v in expected}) for k in range(1, size+1))
                self.assertEqual(stats["cell_prefixes"], prefixes)
                self.assertLessEqual(prefixes, size*len(expected))
        # An explicit stack also handles a path beyond Python's recursion limit.
        self.assertEqual(list(positive_indices(2048, 2048)), [(1,)*2048])
        self.assertEqual(list(positive_indices(2048, 2047)), [])

    def test_subdivision_at_the_boundary(self):
        params = Precision(16, 2)
        delta = slab_width(params)
        self.assertEqual(delta, 3)
        axes = continuous_axes(2, 1040, params)
        coarse, fine = next(axes), next(axes)
        upper = 1024*params.lam
        expected = set()
        for i in range(1, isqrt(upper)//delta+1):
            for j in range(1, isqrt(upper)//delta+1):
                if (i*i+j*j)*delta**2+1 <= upper:
                    expected.add((i, j))
                else:
                    # A discarded cell lies outside the smaller ball.
                    self.assertGreaterEqual(((i-1)**2+(j-1)**2)*delta**2,
                                            31**2*params.lam)
        stats = Counter()
        for x, y in subdivide((coarse, fine), params, stats):
            self.assertEqual(x, coarse)
            self.assertEqual(x.spans, ((0, 1),))
            self.assertTrue(all(hi-lo == delta and lo % delta == 0
                                for lo, hi in y.spans))
            expected.remove(tuple(hi//delta for _, hi in y.spans))
            self.assertLessEqual(x.budget+y.budget, upper)
        self.assertFalse(expected)
        self.assertEqual(stats["families"], 1)
        self.assertLessEqual(stats["cell_prefixes"], 2*stats["subboxes"])

    def test_combined_choices_and_counting_polynomial(self):
        params = Precision(12, 2)
        box = ((0, 257), (1, 2))
        stats = Counter()
        observed = sum(1 for _ in groups(box, params, stats))
        estimate = count_schedule(box, params)
        self.assertEqual(stats["families"], estimate["families"])
        self.assertEqual(stats["subboxes"], observed)
        self.assertEqual(observed, estimate["subboxes"])
        self.assertLessEqual(stats["cell_prefixes"], 2*observed)
        self.assertEqual((stats["families"]-1) % 4, 0)
        # A family with a dozen fine axes should yield immediately.
        p = Precision(66, 12)
        fine = next(islice(continuous_axes(0, 2048, p), 1, None))
        limited = Counter()
        cells = tuple(islice(subdivide((fine,)*12, p, limited), 10))
        self.assertEqual(len(cells), 10)
        self.assertEqual(limited["cell_prefixes"], 24+9)
        self.assertTrue(all(sum(a.budget for a in c) <= 1024*p.lam for c in cells))

    def test_shifted_cells_against_integrated_error_function(self):
        # One Poisson term for each endpoint and orientation, t in [0,2],
        # v in [2,4]. The reference integrates out v analytically and uses
        # independent complex quadrature in t. A reduced Taylor order keeps
        # this a small comparison of individual cells.
        params = Precision(12, 2)
        short = next(axis_choices((1, 2), params))
        start = 1+4*(7-1)
        fine = tuple(islice(continuous_axes(0, 257, params), start, start+4))
        expected = ((Q(-1, 2), 1, 1), (Q(-1, 2), -1, -1),
                    (Q(513, 2), 1, -1), (Q(513, 2), -1, 1))
        self.assertEqual(tuple((a.reference, a.direction, a.sign) for a in fine), expected)
        with ctx.workprec(160):
            pi = arb.pi()
            scale = (pi/3).sqrt()
            for a in fine:
                axes = next(islice(subdivide((a, short), params), 1, None))
                self.assertEqual(axes[0].spans, ((0, 2), (2, 4)))
                s = a.width
                self.assertEqual(s, Q(257, 128))
                candidates = leaves(((Q(1, 3),),), (Q(1, 5),), axes, 2)
                term, = (leaf for leaf in candidates
                         if leaf.imag[0][1] == a.direction*2*s/3)

                def integrand(t, _):
                    phase = Q(1, 5) + (a.reference+a.direction*s*t)/3
                    weight = ((t+4)*scale).erf()-((t+2)*scale).erf()
                    return weight*(2*phase).exp_pi_i()

                reference = acb.integral(integrand, 0, 2)*a.sign*s/2*(-pi*s*s/9).exp()
                degree = 220
                self.assertLess(degree, proof_degree(term, params.lam))
                re, im = contribution(term, degree, 208, 96)
                result = acb(Q(re, 1 << 96), Q(im, 1 << 96))
                self.assertLess(abs(result-reference), Q(1, 1 << 95))


class PrefixTests(unittest.TestCase):
    def test_all_prefixes_and_least_logarithms(self):
        cases = (
            (2, (0,), (1,), (1,)),
            (2, (1, 1), (0, 1), (1, 1)),
            (2, (1, 1), (1, 0), (0, 1)),
            (2, (1, 1), (1, 0), (1, 0)),
            (7, (0,), (2,), (4,)),
            (7, (0,), (2,), (3,)),
            (3, (2, 0), (0, 1), (2, 0)),
            (3, (2, 0), (1, 0), (1, 0)),
            (11, (0,), (2,), (7,)),
        )
        ranks = set()
        for p, rule, g, h in cases:
            with self.subTest(p=p, rule=rule, g=g, h=h):
                solver = ContinuousBlockLog(p, rule, g, h, scalar=literal_scalar)
                ranks.add(solver.d)
                self.assertEqual(solver.d, accelerated_digits(ceil_log2(solver.q)))
                self.assertEqual(solver.base, 1 << ((solver.n+solver.d-1)//solver.d))
                self.assertEqual(len(solver.data.v), solver.d)
                powers = field_power_table(p, rule, g)
                expected = powers.index(h) if h in powers else None
                self.assertEqual(solver.solve(), expected)
                for u in range(solver.q):
                    self.assertEqual(solver.prefix(u), powers[:u].count(h))
                self.assertLessEqual(len(solver.trace), solver.n+1)
                for u in (-1, solver.q):
                    with self.assertRaises(ValueError):
                        solver.prefix(u)
        self.assertEqual(ranks, {1, 2, 3})

    def test_repeated_root_and_nonconstant_coordinate(self):
        solver = ContinuousBlockLog(2, (1, 1), (0, 1), (1, 1), scalar=literal_scalar)
        boxes = tuple(x+y for x, y in product(prefix_boxes(3, solver.base, solver.d), repeat=2))
        s = plan(2, 4, solver.rule, solver.data, boxes)
        self.assertEqual(s.shift, 0)
        places = {pair for block in batches(2, solver.data.bases(), s) for pair in block}
        # Y^2-Y-1 vanishes at 3 modulo 5 and so does its derivative.
        self.assertIn((5, 3), places)
        self.assertEqual((2*3-1) % 5, 0)
        self.assertEqual(solver.prefix(3), 1)
        self.assertEqual(solver.stats["root_evaluations"], len(places))
        solver.stats.clear()
        self.assertEqual(solver.prefix(2), 0)
        self.assertEqual(solver.stats["nonconstant_coordinates"], 1)
        self.assertEqual(solver.stats["shifted"], 1)

    def test_full_gaussian_solver_and_wrapped_count(self):
        solver = ContinuousBlockLog(3, (0,), (2,), (2,))
        self.assertEqual(solver.solve(), 1)
        self.assertEqual(list(solver.trace), [(2, 1), (1, 0)])
        unit = (1, 0)
        extension = ContinuousBlockLog(2, (1, 1), unit, unit)
        self.assertEqual(extension.prefix(2), 2)
        self.assertEqual(extension.solve(), 0)
        for s in (solver, extension):
            self.assertGreater(s.stats["short_boxes"], 0)
            self.assertGreater(s.stats["theta"], 0)
            self.assertEqual(s.stats["root_evaluations"], s.stats["auxiliary_primes"])
            self.assertEqual(s.stats["continuous_boxes"], 0)


if __name__ == "__main__":
    unittest.main()
