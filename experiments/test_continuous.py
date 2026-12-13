"""Regression tests for the continuous-window interval experiments."""

import unittest
from itertools import product
from math import factorial

from flint import acb, arb, ctx, fmpq as Q

from audit_continuous import (
    CUTOFF, ContinuousCheck, Piece, control, example, face_direction, integrate,
    integral_moments, polynomial, quadratic_integral, shift_at_center,
)


class ContinuousTests(unittest.TestCase):
    def test_one_dimensional_integrals(self):
        # Purely imaginary linear and negative quadratic exponents exercise
        # the two different face recurrences against elementary integrals.
        with ctx.workprec(320):
            p = Piece(1, False, Q(0), Q(0), Q(0), Q(1, 2))
            z, s = quadratic_integral((p,), Q(0))
            self.assertTrue(z.contains(acb(2/arb.pi())))
            self.assertEqual(s["singular"], 1)
            q = Piece(1, False, Q(0), Q(0), Q(1), Q(0))
            z, s = quadratic_integral((q,), Q(0))
            self.assertTrue(z.contains(acb((arb.pi().sqrt()/2).erf())))
            self.assertEqual(s["image"], 1)

    def test_complex_singular_system(self):
        # Symmetric over Q[i]. Orthogonality here does not conjugate.
        a = (((Q(-1), Q(0)), (Q(0), Q(-1))),
             ((Q(0), Q(-1)), (Q(1), Q(0))))
        for sign, regular in ((1, True), (-1, False)):
            b = ((Q(0), Q(1, 2)), (Q(-sign, 2), Q(0)))
            solvable, v = face_direction(a, b)
            self.assertEqual(solvable, regular)
            for i, row in enumerate(a):
                result = sum((acb(*x)*acb(*y) for x, y in zip(row, v)), acb(0))
                self.assertEqual(result, acb(*b[i]) if regular else acb(0))
            if not regular:
                self.assertEqual(2 * sum(acb(*x)*acb(*y) for x, y in zip(b, v)), 1)

    def test_four_dimensional_polynomial(self):
        # Expand independently at a grid of cube points. The constant
        # homogeneous coordinate is fixed at one.
        x = Piece(3, True, Q(2), Q(1, 2), Q(1, 2), Q(-1, 4))
        y = Piece(-3, True, Q(3), Q(-1, 3), Q(1, 2), Q(4, 7))
        cross = Q(1, 2)
        a, b = polynomial((x, y), cross)
        real_box = shift_at_center(a)
        imag_box = shift_at_center(b)
        for v in product((Q(0), Q(2, 5), Q(1)), repeat=4):
            w = (Q(1),) + v

            def evaluate(m):
                return sum(m[i][j]*w[i]*w[j] for i, j in product(range(5), repeat=2))

            dx = x.slope*(v[0]-Q(1, 2))
            dy = y.slope*(v[2]-Q(1, 2))
            penalty = Q(CUTOFF**2, 3)*((v[0]+v[1])**2 + (v[2]+v[3])**2)
            re = -5 + dx - Q(2, 3)*dy - (dx*dx+dy*dy)/2 - penalty
            im = -Q(1, 2)*dx + Q(8, 7)*dy + dx*dy
            self.assertEqual((evaluate(a), evaluate(b)), (re, im))
            self.assertLessEqual(real_box[0], re)
            self.assertGreaterEqual(real_box[1], re)
            self.assertLessEqual(imag_box[0], im)
            self.assertGreaterEqual(imag_box[1], im)
            self.assertGreaterEqual(-re, x.minimum() + y.minimum())

    def test_face_moments(self):
        # q(u,v) = -(u+v)^2, giving explicit polynomial moments.
        a = ((Q(0),)*3, (Q(0), Q(-1), Q(-1)), (Q(0), Q(-1), Q(-1)))
        b = ((Q(0),)*3,)*3
        with ctx.workprec(256):
            result, _ = integral_moments(a, b, (Q(0), Q(0)), 7)
            check = acb(0)
            for j in range(8):
                check += (-arb.pi())**j * Q(2**(2*j+2)-2, (2*j+1)*(2*j+2)*factorial(j))
            self.assertTrue(result.overlaps(check))
            result, _ = integrate(a, b)
            # The integral of exp(-pi (u+v)^2) splits at u+v=1.
            pi = arb.pi()
            check = (1 - 2*(-pi).exp() + (-4*pi).exp())/(2*pi)
            check += (2*pi.sqrt()).erf() - pi.sqrt().erf()
            self.assertTrue(result.contains(acb(check)))

    def test_nearly_singular_face_refinement(self):
        # From p=7, U=6, t/q=1/12. Plain low precision cannot certify this
        # integral. Adaptive evaluation must enclose a fresh high-bit result.
        pieces = (
            Piece(3, True, Q(2716993, 280900), Q(-33, 530), Q(9, 265), Q(824, 265)),
            Piece(3, True, Q(126457, 280900), Q(-309, 530), Q(9, 265), Q(88, 265)),
        )
        cross = Q(48, 265)
        with ctx.workprec(160):
            v, stats = quadratic_integral(pieces, cross)
            self.assertLess(v.rad(), Q(1, 1 << 61))
            self.assertGreater(stats["precision_retries"], 0)
        with ctx.workprec(1800):
            ref, _ = integrate(*polynomial(pieces, cross))
            self.assertTrue(v.overlaps(ref))

    def test_bilinear_box_and_small_logarithm(self):
        with ctx.workprec(640):
            check = ContinuousCheck()
            args = 2, 2, Q(1, 3), Q(1, 3)
            z = check.box(*args)
            self.assertTrue(z.contains(control(*args)))
            self.assertGreater(check.stats["coupled"], 0)
            self.assertTrue(all(check.stats[f"k={k}"] for k in range(3)))
            answer, verifier = example(3, 2, 2, all_prefixes=True)
            self.assertEqual(answer, 1)
            self.assertEqual(verifier.runs[2].lifted, 8)
            self.assertEqual(verifier.runs[1].lifted, 3)
            self.assertLess(verifier.max_weighted_error, Q(1, 500))


if __name__ == "__main__":
    unittest.main()
