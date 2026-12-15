"""Exact row checks, scalar deferral, and independent centered quadrature."""

from dataclasses import replace
from itertools import islice
from math import factorial
from random import Random
import unittest

from flint import acb, arb, ctx, fmpq as Q

from accelerated import Axis, contribution, leaves, polynomial_integral
from audit_coupled import check_form, samples
from audit_full_cell import independent, sample
from audit_mixed import minimum_energy, one_integral
from audit_moment_solver import canonical, dyadic, moving_slices
from audit_moments import (Kernel, center, cutoff, evaluate, midpoint_numerator,
                           modular_cell)
from continuous_prefix import axis_choices, continuous_axes, subdivide
from dlog import Precision
from dyadic import pi_fixed
from modular_faces import _Cube, integrate_polynomial, integrate_scaled, moment_rows
from test_modular_faces import (ONE, ZERO, explicit_integral, multiply, random_symmetric,
                               ridge_matrix, separated)


def rescale(matrices, a):
    return tuple(tuple(tuple(a*x for x in row) for row in m) for m in matrices)


class MomentTests(unittest.TestCase):
    def test_validation_and_order_zero(self):
        for func, args in ((moment_rows, ()), (integrate_scaled, (0,))):
            for real, imag, n in (((), (), 0), (((0,),), ((0,),), -1),
                                  (((0, 1), (0, 0)), ((0, 0), (0, 0)), 0)):
                with self.assertRaises(ValueError):
                    func(real, imag, n, *args)
            with self.assertRaises(TypeError):
                func(((0,),), ((0,),), 1.5, *args)
        self.assertEqual(list(moment_rows(((3,),), ((2,),), 0)), [(0, 1, 0, 1)])
        self.assertEqual(integrate_scaled(((3,),), ((2,),), 0, Q(5, 7)), ONE)

    def test_constant_and_large_individual_moments(self):
        # The moment at order 30 greatly exceeds the sum at z=-30.
        for a in ((Q(-30), Q(0)), (Q(1 << 75), Q(-3, 11)), (Q(-7, 9), Q(1, 1 << 150))):
            rows = list(moment_rows(*separated([[a]]), 100))
            self.assertEqual(len(rows), 101)
            power = ONE
            for j, (index, x, y, den) in enumerate(reversed(rows)):
                self.assertEqual(j, index)
                self.assertGreater(den, 0)
                self.assertEqual((Q(x, den), Q(y, den)), tuple(t/factorial(j) for t in power))
                power = multiply(power, a)

    def test_each_row_against_symbolic_integration(self):
        rng = Random(973)
        for dim, n in ((1, 6), (2, 4), (3, 3)):
            entries = random_symmetric(rng, dim)
            got = ZERO
            for k, (j, x, y, den) in enumerate(reversed(list(moment_rows(*separated(entries), n)))):
                self.assertEqual(k, j)
                got = got[0]+Q(x, den), got[1]+Q(y, den)
                self.assertEqual(got, explicit_integral(entries, k))

    def test_binary_split_against_prescaled_recurrence(self):
        rng = Random(373)
        for n in (0, 1, 2, 3, 4, 7, 11, 32, 81):
            for dim in range(4):
                matrices = separated(random_symmetric(rng, dim))
                for a in (Q(7, 32), Q(-3, 5), Q(1, 2**140), Q(0), Q(-1)):
                    with self.subTest(n=n, dim=dim, a=a):
                        self.assertEqual(integrate_scaled(*matrices, n, a),
                                         integrate_polynomial(*rescale(matrices, a), n))

    def test_diagonal_layers_equal_complete_vectors(self):
        rng = Random(143114)
        for dim in range(5):
            variables = tuple(Q((-2)**i, i+1) for i in range(dim))
            for matrix in (random_symmetric(rng, dim),
                           ridge_matrix(variables, Q(-3), (Q(-1, 17), Q(1, 3)), 1),
                           ridge_matrix(variables, Q(2, 9), (Q(1, 1 << 162), Q(-2)), 2)):
                cube = _Cube(*separated(matrix), 24)
                actual = list(cube.diagonal())
                self.assertEqual(cube.cache, {})
                expected = cube.complete((-1,)*dim)
                self.assertEqual(actual, [(x & cube.mask, y & cube.mask) for x, y in expected])
                self.assertEqual(cube.scaled(Q(-5, 24)), cube.scaled(Q(-5, 24), stream=False))
        cube = _Cube(*separated(random_symmetric(rng, 5)), 2)
        with self.assertRaises(ValueError):
            next(cube.diagonal())

    def test_singular_and_middle_face_split(self):
        for exponent in (1, 2):
            variables = tuple(Q((-2)**i, i+3) for i in range(5))
            mat = separated(ridge_matrix(variables, Q(2, 7), (Q(1, 5), Q(1, 11)), exponent))
            a = Q(-(2**35+1), 7*2**70)
            rows = list(moment_rows(*mat, 5))
            value = ZERO
            for _, x, y, den in rows:
                value = a*value[0]+Q(x, den), a*value[1]+Q(y, den)
            self.assertEqual(integrate_scaled(*mat, 5, a), value)
            self.assertEqual(value, integrate_polynomial(*rescale(mat, a), 5))

    def test_exact_deferred_pi_matches_original(self):
        _, term = sample()
        data = term.real, term.imag
        for n, work in ((8, 80), (39, 192), (130, 319)):
            a = Q(pi_fixed(work), 1 << work)
            self.assertEqual(polynomial_integral(term, n, work),
                             integrate_polynomial(*rescale(data, a), n))


class CenteredTests(unittest.TestCase):
    def test_coupled_axis_choices(self):
        seen = set()
        signs = set()
        for first, second, offset, term in samples():
            check_form(term, offset)
            seen.add((first, second, offset))
            signs.add((term.sign, term.imag[1][3] > 0, offset))
        self.assertEqual(len(seen), 32)
        self.assertEqual(len(signs), 8)
        with self.assertRaises(ArithmeticError):
            check_form(replace(term, imag=term.real), offset)
        with self.assertRaises(ArithmeticError):
            check_form(term, offset+3)

    def test_midpoints_and_grid_checks(self):
        with ctx.workprec(80):
            for n in range(-5, 6):
                self.assertEqual(midpoint_numerator(arb(Q(n, 2)), 0), (n+1)//2)
            self.assertEqual(dyadic(acb(Q(-7, 8), Q(1, 4)), 4000, 120),
                             (-7 << 3997, 1 << 3998))
            with self.assertRaises(ArithmeticError):
                dyadic(acb(arb(1, 1)), 4000, 10)

    def test_geometric_reduction_of_slices(self):
        matrix = ((Q(-2, 7), Q(1, 4)), (Q(8, 5), Q(-1, 2)))
        linear = (Q(1, 3), Q(-1, 9))
        box = ((0, 2), (1, 2), (0, 3), (1, 2))
        with ctx.workprec(160):
            for y, (a, b) in enumerate(moving_slices(matrix, linear, box)):
                slope, conjugate = canonical(a)
                part = 1+acb(2*slope).exp_pi_i()
                got = acb(2*b).exp_pi_i()*(part.conjugate() if conjugate else part)
                expected = sum(acb(2*((x*matrix[0][0]+matrix[1][0]+linear[0])*y +
                                       x*matrix[0][1]+matrix[1][1]+linear[1])).exp_pi_i()
                               for x in range(2))
                self.assertTrue(expected.overlaps(got))
        with self.assertRaises(ValueError):
            list(moving_slices(matrix, linear, ((0, 2),)*4))

    def test_constant_center_and_zero_radius(self):
        k = Kernel(((Q(0), Q(0)), (Q(0), Q(0))), Q(0), Q(2), Q(2))
        with ctx.workprec(180):
            self.assertEqual(cutoff(k, 90)[0], 0)
            x, y, n, _ = modular_cell(k, 90)
            self.assertEqual((y, n), (0, 0))
            self.assertLess(abs(Q(x, 1 << 90)-(-2*arb.pi()).exp()), Q(1, 1 << 90))

    def test_full_cell_reference_at_smaller_degree(self):
        _, term = sample()
        x = Axis(Q(257, 64), Q(-1, 2), ((0, 3), (3, 6)), 1)
        with ctx.workprec(192):
            independent_value = independent()
            self.assertTrue(independent_value.overlaps(one_integral(term, x)/arb(term.den).sqrt()))
            a, b = contribution(term, 400, 220, 104)
            self.assertLess(abs(acb(a, b)/(1 << 104)-independent_value), Q(1, 1 << 104))

    def test_centered_cells_against_acb_quadrature(self):
        params = Precision(14, 2)
        y = next(axis_choices((1, 2), params))
        with ctx.workprec(192):
            for level in (6, 9):
                start = 1+4*(level-1)
                for x in islice(continuous_axes(0, 257, params), start, start+4):
                    axes = next(islice(subdivide((x, y), params), 1, None))
                    choices = leaves(((Q(1, 3),),), (Q(1, 5),), axes, 16)
                    term = min(choices, key=minimum_energy)
                    k, angle, conjugate = center(term, minimum_energy(term))
                    a, b, n, _ = modular_cell(k, 128)
                    self.assertGreater(n, 0)
                    self.assertEqual(ctx.prec, 192)
                    value = acb(a, -b if conjugate else b)*acb(angle).exp_pi_i()*term.sign
                    ref = one_integral(term, axes[0])
                    self.assertLess(abs(value/(1 << 128)-ref), Q(2, 1 << 128))
                    bad = replace(term, imag=term.real)
                    with self.assertRaises(ArithmeticError):
                        center(bad, minimum_energy(term))

    def test_forced_box_and_default_threshold(self):
        with self.assertRaises(ValueError):
            evaluate(2, Q(1, 2), Q(0), 5)
        with self.assertRaises(ValueError):
            evaluate(257, Q(1, 3), Q(0), 14, jobs=0)
        with ctx.workprec(192):
            result, counts, bounds = evaluate(2, Q(1, 2), Q(0), 5, force=True)
            self.assertTrue(result.contains(0))
            self.assertLess(abs(result), Q(1, 1 << 100))
            self.assertGreater(counts["moments"], counts["kernels"])
            self.assertEqual(counts["points"], counts["integrated"]+counts["bounded_directly"])
            self.assertEqual(set(bounds), {"masks", "lost_cells", "lost_nodes", "tiny"})


if __name__ == "__main__":
    unittest.main()
