"""Cross-check duplication with explicit series and exact special values."""

from itertools import product
import unittest

from flint import acb, arb, ctx, fmpq as Q

from audit_duplication import example
from audit_adaptive import check_results, gap_check, height_check
from duplication import dot, gram_schmidt, nearest_points, orbit, theta_fixed, theta_interval


def literal(basis, shift, xi):
    # For these specific inputs ||sum z_i b_i||_infty >= ||z||_infty,
    # d <= 3 and ||shift||_infty <= 1. Beyond the box, the shell m >= 11
    # has mass at most (2*m+1)^3 * exp(-pi*(m-1)^2). The sum is < 2^-428.
    d = len(basis)
    value = acb(0)
    with ctx.workprec(320):
        for z in product(range(-10, 11), repeat=d):
            p = tuple(shift[j]+sum(z[i]*basis[i][j] for i in range(d)) for j in range(d))
            energy = dot(p, p)
            value += (-arb.pi()*arb(energy)).exp() * acb(2*dot(p, xi)).exp_pi_i()
        spill = arb(0, Q(1, 1 << 420))
        return value + acb(spill, spill)


class DuplicationTests(unittest.TestCase):
    def test_geometry_vs_direct_and_lean(self):
        check_results(False)

    def test_nearest_gap_including_ties(self):
        self.assertGreater(gap_check(32), 0)

    def test_large_denominator_with_large_gap(self):
        old, new = height_check()
        self.assertLess(new[1], old[1] // 100)

    def test_very_near_ties(self):
        eps = Q(1, 1 << 67)
        shape = orbit(((1,),), (Q(1, 2) - eps,), tight=True)
        self.assertEqual(Q(shape.gap, shape.denominator**2), 2*eps)
        self.assertEqual(len(shape.levels[2].points), 1)
        # The new test still takes account of a genuine small gap.
        self.assertGreater(shape.schedule(64)[0], 66)
        with ctx.workprec(220):
            v = theta_interval(((1,),), (Q(1, 2) - eps,), (Q(1, 3),), 100, tight=True)
            ref = literal(((1,),), (Q(1, 2) - eps,), (Q(1, 3),))
            self.assertTrue(v.overlaps(ref))

    def test_all_ties_and_parities(self):
        # The two nearest ambient integers -1 and +1 have the same parity.
        # Their *lattice coefficients* (0 and -1) have different parities.
        rows = ((2, 0, 0), (0, 2, 0), (0, 0, 2))
        delta, points, _ = nearest_points(rows, (1, 1, 1), gram_schmidt(rows))
        self.assertEqual(delta, 3)
        self.assertEqual(set(points), set(product((-1, 1), repeat=3)))
        self.assertEqual(len(orbit(rows, (1, 1, 1)).levels), 16)

    def test_shell_and_weight_gaps(self):
        shape = orbit(((2, 0), (Q(-1, 2), Q(3, 2))), (Q(1, 3), Q(-2, 5)))
        for i, row in enumerate(shape.edges()):
            self.assertEqual(len(row), 4)
            self.assertEqual(row[0], (i, 0, 0))
            self.assertTrue(all(gap >= 0 for _, _, gap in row))
        depth, bits = shape.schedule(128)
        self.assertGreaterEqual(1 << depth, 1+shape.denominator**2*(bits+shape.mass_bits))

    def test_absolute_error_against_literal_sums(self):
        inputs = [
            (((1,),), (Q(1, 3),), (Q(2, 7),)),
            (((2, 0), (Q(-1, 2), Q(3, 2))), (Q(1, 3), Q(1, 2)), (Q(-1, 3), Q(2, 5))),
            (((2, 0, 0), (0, 2, 0), (1, 0, 2)), (1, Q(-1, 2), 0),
             (Q(5, 11), Q(1, 4), Q(-1, 6))),
        ]
        with ctx.workprec(256):
            for basis, shift, xi in inputs:
                reference = literal(basis, shift, xi)
                value = theta_interval(basis, shift, xi, 117)
                self.assertTrue(value.overlaps(reference))
                self.assertLess(abs(reference - value), Q(1, 1 << 110))
                a, b = theta_fixed(basis, shift, xi, 70)
                v = acb(Q(a, 1 << 70), Q(b, 1 << 70))
                self.assertLess(abs(reference-v), Q(1, 1 << 70))

    def test_mass_in_anisotropic_lattice(self):
        # Poisson gives theta(2^-w Z) = 2^w theta(2^w Z).
        # The correction for this diagonal example is below 2^(-500).
        for w in (16, 64, 160):
            basis = ((Q(1, 1 << w), 0), (0, 1 << w))
            with ctx.workprec(512):
                result = theta_interval(basis, (0, 0), (0, 0), 88)
                self.assertLess(abs(result-(1 << w)), Q(1, 1 << 85))

    def test_zero_shift_and_exact_cancellation(self):
        # Pair x with -x in the coset of odd integers.
        value = theta_interval(((2,),), (1,), (Q(1, 4),), 100)
        self.assertTrue(value.contains(0))
        self.assertEqual(theta_fixed(((2,),), (1,), (Q(1, 4),), 48), (0, 0))

    def test_periodic_shift_and_generator_order(self):
        a = ((2, 0), (1, 3))
        x = (Q(1, 3), Q(-2, 5))
        y = (x[0]+13, x[1]+9)
        xi = (Q(1, 5), Q(-3, 7))
        self.assertTrue(theta_interval(a, x, xi).overlaps(theta_interval(a[::-1], y, xi)))

    def test_singular_and_shape_errors(self):
        for basis, c in [(((0,),), (0,)), (((1,),), ()), (((1, 3), (2, 6)), (1, 1))]:
            with self.assertRaises(ValueError):
                orbit(basis, c)

    def test_concrete_dlog(self):
        x, v = example(5, 2, 3, all_prefixes=True)
        self.assertEqual(x, 3)
        self.assertEqual([v.runs[u].count for u in (1, 2, 3, 4)], [0, 0, 0, 1])
        self.assertEqual(len(v.checked), 60)
        self.assertGreater(v.work["theta"], 0)
        self.assertIsNone(example(5, 4, 2)[0])


if __name__ == "__main__":
    unittest.main()
