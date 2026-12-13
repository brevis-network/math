"""Exact cross-checks for the vector implementation of the face recurrence."""

from itertools import product
from math import prod
from random import Random
import unittest

from flint import fmpq as Q

from modular_faces import integrate_polynomial


ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def multiply(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def separated(entries):
    return tuple(tuple(tuple(value[k] for value in row) for row in entries)
                 for k in (0, 1))


def random_symmetric(rng, dim):
    def rat():
        return Q(rng.randrange(-19, 20), rng.choice((1, 3, 5, 7)) << rng.randrange(7))
    m = [[ZERO]*(dim+1) for _ in range(dim+1)]
    for i in range(dim+1):
        for j in range(i+1):
            m[i][j] = m[j][i] = (rat(), rat())
    return m


def explicit_integral(entries, degree):
    """Use the existing expanded-polynomial oracle only on tiny instances."""
    import sympy as sp
    from verify_faces import Cube

    def lift(x):
        return sp.Rational(int(x[0].p), int(x[0].q)) + sp.I*sp.Rational(
            int(x[1].p), int(x[1].q))
    a = [[lift(v) for v in row[1:]] for row in entries[1:]]
    b = [2*lift(v) for v in entries[0][1:]]
    cube = Cube(a, b, lift(entries[0][0]), degree)
    result = sp.expand(cube.direct()).as_real_imag()
    return tuple(Q(int(x.p), int(x.q)) for x in result)


def ridge(degree, variables, constant, scale, exponent):
    """Independent high-order oracle for a power of an affine form.

    Integrate (constant + sum(a_i*x_i))**k by successive antiderivatives.
    An alternating sum of endpoint powers replaces the face recurrence.
    """
    s = len(variables)
    corners = [(prod(2*side-1 for side in vertex),
                constant+sum(a*b for a, b in zip(variables, vertex)))
               for vertex in product((0, 1), repeat=s)]
    total = ZERO
    term = ONE
    for j in range(degree+1):
        k = exponent*j
        value = sum(sign*x**(k+s) for sign, x in corners)
        value /= prod(variables) * prod(range(k+1, k+s+1))
        total = tuple(x+value*y for x, y in zip(total, term))
        term = tuple(x/(j+1) for x in multiply(term, scale))
    return total


def ridge_matrix(variables, constant, scale, exponent):
    vec = (constant,) + tuple(variables)
    if exponent == 2:
        return [[tuple(a*b*v for v in scale) for b in vec] for a in vec]
    m = [[ZERO]*len(vec) for _ in vec]
    for i, a in enumerate(vec):
        m[0][i] = m[i][0] = tuple(v*a/(2 if i else 1) for v in scale)
    return m


class TestModularFaces(unittest.TestCase):
    def compare(self, entries, degree):
        got = integrate_polynomial(*separated(entries), degree)
        self.assertIsInstance(got, tuple)
        self.assertTrue(all(isinstance(v, Q) for v in got))
        self.assertEqual(got, explicit_integral(entries, degree))

    def test_zero_dimension(self):
        value = Q(-4, 15), Q(7, 32)
        term = total = ONE
        for n in range(15):
            self.assertEqual(integrate_polynomial(*separated([[value]]), n), total)
            term = tuple(x/(n+1) for x in multiply(term, value))
            total = tuple(x+y for x, y in zip(total, term))

    def test_bad_shape(self):
        with self.assertRaises(ValueError):
            integrate_polynomial((), (), 0)
        with self.assertRaises(ValueError):
            integrate_polynomial(((0,),), ((0,),), -1)
        with self.assertRaises(ValueError):
            integrate_polynomial(((0, 0), (0, 0)), ((0,),), 2)
        with self.assertRaises(ValueError):
            integrate_polynomial(((0, 0), (0, 0)), ((0, 1), (0, 0)), 2)
        with self.assertRaises(TypeError):
            integrate_polynomial(((0,),), ((0,),), 2.5)

    def test_dense_with_direct(self):
        rng = Random(21876)
        for dim, n in ((1, 7), (2, 4), (3, 3), (4, 2)):
            for _ in range(3):
                with self.subTest(s=dim, degree=n):
                    self.compare(random_symmetric(rng, dim), n)

    def test_complex_singular_with_direct(self):
        rng = Random(9170)
        for s in (2, 3, 4):
            for in_image in (True, False):
                # A=vv.T can have A^2=0 even though A != 0.
                v = [ONE, (Q(0), Q(1))] + [ZERO]*(s-2)
                for random_direction in (False, True):
                    matrix = random_symmetric(rng, s)
                    if random_direction:
                        v = matrix[0][1:]
                    for i in range(s):
                        for j in range(s):
                            matrix[i+1][j+1] = multiply(v[i], v[j])
                        matrix[0][i+1] = matrix[i+1][0] = multiply(v[i], (Q(-1, 8), Q(3, 5)))
                    if not in_image:
                        # Add e1 to move b outside span(v).
                        self.assertNotEqual(v[1], ZERO)
                        a, b = matrix[0][1]
                        matrix[0][1] = matrix[1][0] = (a+1, b)
                    with self.subTest(dim=s, image=in_image, random=random_direction):
                        self.compare(matrix, 3 if s < 4 else 2)

    def test_affine_and_constant_with_direct(self):
        for dim in (1, 2, 3):
            values = tuple(Q((-2)**i, 7) for i in range(dim))
            matrix = ridge_matrix(values, Q(3, 4), (Q(-2), Q(3, 2)), 1)
            self.compare(matrix, 5)
            for k in range(1, dim+1):
                matrix[0][k] = matrix[k][0] = ZERO
            self.compare(matrix, 5)

    def test_high_degree_and_large_binary_denominators(self):
        for n, exponent, variables, scale in (
            (120, 1, (Q(1, 3), Q(-5, 2)), (Q(3, 5), Q(7, 8))),
            (96, 2, (Q(-5, 7), Q(2), Q(7, 2)), (Q((1<<129)-1, 1<<129), Q(2, 3))),
            (80, 2, (Q(1), Q(-1), Q(3, 2), Q(1, 4)), (Q(3, 8), Q(-3, 5))),
            (84, 2, (Q(9, 5),), (Q(1<<70), Q(3, 1<<101))),
        ):
            constant = Q(5, 16)
            matrix = ridge_matrix(variables, constant, scale, exponent)
            with self.subTest(degree=n, exponent=exponent):
                got = integrate_polynomial(*separated(matrix), n)
                self.assertEqual(got, ridge(n, variables, constant, scale, exponent))

    def test_middle_face_split(self):
        # Above the fixed leaf cutoff, targets and intermediate faces vary.
        rng = Random(72359)
        self.compare(random_symmetric(rng, 5), 2)
        for s, n, exponent in ((5, 5, 1), (6, 7, 2)):
            variables = tuple(Q((-2)**i, i+3) for i in range(s))
            scale, constant = (Q(7, 18), Q(-5, 4)), Q(-11, 3)
            matrix = ridge_matrix(variables, constant, scale, exponent)
            expected = ridge(n, variables, constant, scale, exponent)
            self.assertEqual(integrate_polynomial(*separated(matrix), n), expected)

    def test_separable_quadratic(self):
        # Product of univariate generating series truncated at total order N.
        n = 81
        coefs = ((Q(5, 6), Q(-3, 8)), (Q(-1, 16), Q(2, 7)), (Q(1, 11), Q(-1)))
        matrix = [[ZERO]*4 for _ in range(4)]
        series = [ONE] + [ZERO]*n
        for k, a in enumerate(coefs, 1):
            matrix[k][k] = a
            power = ONE
            factor = []
            for j in range(n+1):
                factor.append(tuple(v/(2*j+1) for v in power))
                power = tuple(v/(j+1) for v in multiply(power, a))
            conv = []
            for j in range(n+1):
                pieces = [multiply(series[i], factor[j-i]) for i in range(j+1)]
                conv.append(tuple(sum(col) for col in zip(*pieces)))
            series = conv
        expected = tuple(sum(col) for col in zip(*series))
        self.assertEqual(integrate_polynomial(*separated(matrix), n), expected)


if __name__ == '__main__':
    unittest.main()
