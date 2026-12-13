"""Regression tests for the finite examples and the geometry of the proof."""

import random
import unittest
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod

from flint import acb, arb, ctx, fmpq as Q, fmpq_mat

from audit_long import Rectangle, geometric_check
from audit_small import check_instance
from gaussian_boxes import (
    Parameters, boundary_weights, box_sum, grid_bound, grid_window,
    quadrature, refinement, window,
)
from theta_lattice import (
    dot, gauss, gaussian_sum, geometry, hkz, minus_multiple, orthogonalize,
    reverse_dual, sphere, split_lattice, unit,
)
from digit_arithmetic import digits_of, prefix_boxes
from verify_dlog import Verifier, crt_full, crt_mod_p


def matrix(rows):
    return tuple(tuple(Q(x) for x in row) for row in rows)


class RectangleTests(unittest.TestCase):
    def test_complement_orthogonality(self):
        for q in (3, 4, 5, 7, 9):
            for a in range(1, q):
                if gcd(a, q) != 1:
                    continue
                for x, y, b in product(range(1, q+1), range(1, q+1), (0, 1, q-1)):
                    case = Rectangle(x, y, q, a, b, 160, Parameters("grid"))
                    reference = geometric_check(case)
                    for rev in (False, True):
                        result = geometric_check(case, complement=True, reverse=rev)
                        self.assertTrue(reference.overlaps(result), (case, rev))
                        self.assertLess(abs(reference - result), Q(1, 1 << 120))

    def test_complement_rejects_invalid_input(self):
        for x, y, a in ((5, 1, 1), (1, 0, 3), (3, 3, 2)):
            with self.assertRaises(ValueError):
                geometric_check(Rectangle(x, y, 4, a, 0, 160, Parameters("grid")),
                                complement=True)


def brute_sphere(rows, shift, radius2):
    """Independent finite search via coordinate projections, no GS recursion."""
    b = fmpq_mat(rows)
    gram_inv = (b * b.transpose()).inv()
    delta = (fmpq_mat([shift]) * b.transpose() * gram_inv).entries()
    ranges = []
    for i, x in enumerate(delta):
        w = isqrt(int((radius2 * gram_inv[i, i]).floor())) + 2
        center = int((-x).floor())
        ranges.append(range(center - w, center + w + 1))
    for z in product(*ranges):
        point = shift
        for k, v in zip(z, rows):
            point = minus_multiple(point, -k, v)
        norm = dot(point, point)
        if norm <= radius2:
            yield z, norm


def literal_gaussian(a, c, widths, centers):
    """Finite reference sum with an independent bound on all omitted terms."""
    d = len(c)
    axes = []
    mass, error = arb(1), arb(0)
    for s, y in zip(widths, centers):
        lo = int((y - 6*s).floor())
        hi = int((y + 6*s).ceil())
        axis = [(x, gauss(((x - y) / s)**2)) for x in range(lo, hi + 1)]
        axes.append(axis)
        edge = 2 * gauss(Q(36)) / (1 - gauss(12 / s))
        error = error * (1 + s) + mass * edge
        mass *= 1 + s
    total = acb(0)
    for terms in product(*axes):
        x = tuple(t[0] for t in terms[:d])
        y = tuple(t[0] for t in terms[d:])
        phase = dot(c, y) + sum(i * dot(row, y) for i, row in zip(x, a))
        total += prod(t[1] for t in terms) * unit(phase)
    spill = arb(0, error.upper())
    return total + acb(spill, spill)


class FixedPrecision(unittest.TestCase):
    def setUp(self):
        self.old_precision = ctx.prec
        ctx.prec = 160

    def tearDown(self):
        ctx.prec = self.old_precision


class ArithmeticTests(FixedPrecision):
    def test_digit_partition(self):
        for d, base in [(1, 8), (3, 4), (5, 2)]:
            for stop in range(base**d):
                expected = Counter(digits_of(i, base, d) for i in range(stop))
                boxes = tuple(prefix_boxes(stop, base, d))
                actual = Counter(z for box in boxes for z in product(
                    *(range(lo, hi) for lo, hi in box)))
                self.assertEqual(actual, expected)
                self.assertLessEqual(len(boxes), d)

    def test_small_crt_including_zero_and_wrapping_correction(self):
        moduli = (3, 5, 11, 13)
        for z in range((prod(moduli) - 1) // 4 + 1):
            residues = tuple((r, z % r) for r in moduli)
            self.assertEqual(crt_full(residues), (z, prod(moduli)))
            for p in (3, 7, 31):
                self.assertEqual(crt_mod_p(p, residues), z % p)

    def test_generator_non_generator_and_missing_log(self):
        for p, g, h, expected in (
            (2, 1, 1, 0), (5, 1, 1, 0), (5, 1, 2, None),
            (5, 2, 3, 3), (7, 2, 4, 2), (7, 2, 3, None),
        ):
            with self.subTest(p=p, g=g, h=h):
                stats = check_instance(p, g, h)
                self.assertEqual(stats["solved"], int(expected is not None))
                self.assertEqual(Verifier(p, g, h).solve(), expected)

    def test_hand_example(self):
        s = Verifier(7, 2, 4, 2)
        self.assertEqual(s.solve(), 2)
        self.assertEqual(s.prefix(6).lifted, 6186)
        self.assertEqual(s.prefix(6).histograms[5], (15, 4, 12, 5))
        self.assertEqual(s.prefix(6).count, 2)
        self.assertEqual(s.prefix(3).lifted, 783)
        self.assertEqual(s.prefix(2).count, 0)
        self.assertLess(s.max_weighted_error, Q(1, 10**8))

    def test_scale_grid_end_to_end(self):
        cfg = Parameters("grid", mesh=2, support=5, radius2=18)
        stats = check_instance(3, 2, 2, 1, cfg)
        for key in ("k=0", "k=1", "k=2", "coupled", "weighted"):
            self.assertGreater(stats[key], 0)


class GridTests(FixedPrecision):
    def test_parity_and_exact_boundary_identity(self):
        mask = refinement(4, 9, 80)
        support = len(mask) // 2
        self.assertEqual(sum(mask[::2]), 1)
        self.assertEqual(sum(mask[1::2]), 1)
        for n in (2, 4, 16, 18, 20, 64):
            # Start with all fine-grid coefficients, literally subtract
            # every shifted copy of the mask from the preceding level.
            expected = Counter({i: Q(1) for i in range(n)})
            for j in range(n // 2):
                for u, b in enumerate(mask, -support):
                    expected[2*j + u] -= b
            compressed = tuple(boundary_weights(n, mask))
            self.assertEqual(dict(compressed), {k: v for k, v in expected.items() if v})
            self.assertEqual(len(compressed), len(dict(compressed)))
            self.assertLessEqual(len(compressed), 4 * support)

    def test_proof_parameters(self):
        for n, r, length in [(2, 5, 2), (3, 19, 4)]:
            for level in (0, None):
                cfg = Parameters.theoretical(n, 2, r, level)
                m = (cfg.mask_bits - 2) // 4
                with ctx.workprec(cfg.mask_bits + 128):
                    self.assertLess(grid_bound(length, cfg), Q(length, 1 << (2*m)))

    def test_remote_boundary_centers(self):
        cfg = Parameters("grid", mesh=2, support=28, mask_bits=256)
        terms, err = window((0, 4), cfg)
        self.assertTrue(any(t.center < -22 for t in terms))
        self.assertLess(err, Q(1, 50))

    def test_long_interval_compression(self):
        length = 2**40 + 31
        cfg = Parameters("grid", mesh=16, support=256, mask_bits=192)
        with ctx.workprec(256):
            total = sum(1 for _ in grid_window(0, length, cfg))
            self.assertLess(total, 50000)
            self.assertLess(grid_bound(length, cfg), Q(1, 2**100))

    def test_independent_quadrature(self):
        for order in range(2, 10):
            rule = quadrature(order, 2)
            for k in range(order):
                self.assertEqual(sum(w * x**k for x, w in rule), Q(1, k+1))
        self.assertLess(window((-3, 1), Parameters("quadrature"))[1], Q(1, 100))

    def test_refuse_unsafe_rounding(self):
        cfg = Parameters("quadrature", order=2)
        with self.assertRaisesRegex(ArithmeticError, "window too coarse"):
            box_sum(((Q(1, 3),),), (Q(0),), ((0, 4), (0, 4)), cfg)


class GeometryTests(FixedPrecision):
    def test_shifted_sphere_against_direct_search(self):
        rng = random.Random(20261212)
        for dim in (2, 3, 4):
            rows = matrix([[Q(6 * (i == j) + rng.randrange(-2, 3), 4)
                            for j in range(dim)] for i in range(dim)])
            for step in range(5):
                shift = tuple(Q((10**14 if step == 0 else 0) + rng.randrange(-5, 6), 7)
                              for _ in rows)
                bound = Q(step + 1, 2)
                self.assertEqual(dict(sphere(orthogonalize(rows), shift, bound)),
                                 dict(brute_sphere(rows, shift, bound)))

    def test_hkz_projected_shortest_vectors(self):
        rng = random.Random(8835)
        for dim in (2, 3, 4):
            for _ in range(4):
                rows = matrix([[Q(7 * (i == j) + rng.randrange(-2, 3), 5)
                                for j in range(dim)] for i in range(dim)])
                reduced = hkz(rows)
                transform = fmpq_mat(reduced) * fmpq_mat(rows).inv()
                self.assertEqual(abs(transform.det()), 1)
                self.assertTrue(all(x.q == 1 for x in transform.entries()))
                _, squares, mu = orthogonalize(reduced)
                self.assertTrue(all(abs(t) <= Q(1, 2) for row in mu for t in row))
                current = reduced
                for h in squares:
                    points = brute_sphere(current, (Q(0),) * dim, h)
                    self.assertEqual(min(s for _, s in points if s), h)
                    v = current[0]
                    current = tuple(minus_multiple(w, dot(w, v)/h, v)
                                    for w in current[1:])

    def test_nontrivial_dual_recursion(self):
        # Three successive ranks and truncations are (4,3),(3,1),(1,0).
        rows = matrix([[101, 0, 0, 0], [0, 102, 0, 0],
                       [0, 51, 89, 0], [0, 0, 0, 200]])
        rows = tuple(tuple(x / 100 for x in v) for v in rows)
        basis, k = split_lattice(rows)
        self.assertEqual(k, 2)
        transform = fmpq_mat(basis) * fmpq_mat(rows).inv()
        self.assertEqual(abs(transform.det()), 1)
        self.assertTrue(all(x.q == 1 for x in transform.entries()))
        self.assertEqual(reverse_dual(reverse_dual(rows[:3])), rows[:3])

    def test_poisson_vs_direct_gaussians(self):
        a = ((Q(1, 4),),)
        c = (Q(1, 6),)
        centers = (Q(1, 2), Q(2, 3))
        covered = set()
        stats = Counter()
        for sx, sy in [(1, 1), (2, 3), (1, 2), (3, 1), (Q(1, 3), Q(1, 2))]:
            widths = (Q(sx), Q(sy))
            covered.add(geometry(a, widths).k)
            test = gaussian_sum(a, c, widths, centers, 48, stats)
            direct = literal_gaussian(a, c, widths, centers)
            self.assertTrue(test.overlaps(direct))
            self.assertLess(abs(test - direct), Q(1, 10**28))
        self.assertEqual(covered, {0, 1, 2})
        self.assertGreater(stats["coupled"], 0)
        a = ((Q(1, 3), Q(3, 4)), (Q(1, 9), Q(5, 8)))
        c = (Q(1, 4), Q(1, 2))
        widths = (Q(1, 2),) * 4
        centers = (Q(1, 2), Q(1, 5), Q(1, 3), Q(4, 7))
        test = gaussian_sum(a, c, widths, centers, 48)
        direct = literal_gaussian(a, c, widths, centers)
        self.assertTrue(test.overlaps(direct))
        self.assertLess(abs(test - direct), Q(1, 10**28))


if __name__ == "__main__":
    unittest.main()
