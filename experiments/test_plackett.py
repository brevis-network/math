"""Finite checks for the paired Plackett construction."""

from itertools import product
from math import prod
import unittest

from flint import acb, arb, ctx, fmpq as Q

from audit_plackett import (
    AB, F, PairTerm, Window, action, complete_square, decay, direct_ball, dot,
    finite_example, infinite_epsilon, integrand, interpolation, lattice_inputs,
    lattice_pair, midpoint_rule,
    pair_energy, plackett, real_pair_grid, shell, shell_example, windows,
)


class PlackettTests(unittest.TestCase):
    def test_integral_direction_and_endpoints(self):
        with ctx.workprec(200):
            for x, y in ((Q(1, 3), Q(5, 2)), (Q(-7, 4), Q(4, 7)),
                         (Q(-5, 8), Q(-1, 2)), (Q(0), Q(5))):
                result = plackett(x, y)
                self.assertTrue(result.overlaps(acb(F(x)*F(y))))
                self.assertLess(abs(result-F(x)*F(y)), Q(1, 1 << 160))
                self.assertTrue(integrand(x, y, acb(0)).contains(2*x*y))
                self.assertTrue(integrand(x, y, acb(1)).contains(0))
            for v in (Q(1, 100), Q(1, 2), Q(3, 4), Q(1)):
                a, b = AB(v)
                u = (1-v*v)/(2*v)
                self.assertEqual(a*a+b*b, 1)
                self.assertEqual(b, u*a)
                # Reversing the limits contributes minus du/dv.
                self.assertEqual(a*(1+v*v)/(2*v*v), 1/v)

    def test_signed_telescope(self):
        with ctx.workprec(200):
            for lo, length, levels in ((0, 1, 2), (-3, 5, 4), (4, 6, 1)):
                terms = tuple(windows(lo, length, levels))
                self.assertEqual(len(terms), 1+2*levels)
                s = Q(length, 1 << levels)
                for y in range(lo-2, lo+length+2):
                    z = Q(2*(y-lo)+1, 2)
                    expected = F(z/s)-F((z-length)/s)
                    observed = sum(w.value(y) for w in terms)
                    self.assertLess(abs(expected-observed), Q(1, 1 << 168))

    def test_rational_weights(self):
        for order in (1, 3, 8, 10):
            formula = midpoint_rule(order, 3)
            self.assertTrue(all(0 < v < 1 for v, _ in formula))
            for k in range(order):
                self.assertEqual(sum(w*v**k for v, w in formula), Q(1, k+1))
        self.assertLess(min(w for v, w in formula), 0)
        for is_tau in (False, True):
            for degree in (1, 5, 12):
                grid = (interpolation(Q(0), Q(1, 4*degree), degree, True) if is_tau
                        else interpolation(Q(2), Q(1, 64*degree), degree, False))
                for k in range(degree+1):
                    got = tuple(sum(w[t]*node**k for node, w in grid) for t in (0, 1))
                    expected = ((1, 0), (0, 1), (-1, 0), (0, -1))[k % 4]
                    if not is_tau and k:
                        expected = (0, 0)
                    self.assertEqual(got, expected)

    def test_all_eight_terms_at_real_and_imaginary_nodes(self):
        with ctx.workprec(200):
            v, eps, n = Q(3, 7), Q(129, 64), 8
            y = (0, -1)
            for coarse_a, coarse_b in product((False, True), repeat=2):
                axes = (Window(Q(-1, 2), Q(3, 2), not coarse_a, -1),
                        Window(Q(3, 2), Q(2), not coarse_b))
                grid, sine, _ = real_pair_grid(axes, y, ((v, Q(1)),), n, Q(2))
                z = tuple(w.z(t) for w, t in zip(axes, y))
                damping = decay(eps*dot(z, z))
                direct = sum((i*j*integrand(axes[0].argument(z[0], i),
                                             axes[1].argument(z[1], j), acb(v))
                              for i, j in product((-1, 1), repeat=2)), acb(0))
                self.assertLess(abs(-direct-sine), Q(1, 1 << 160))
                for tau, expected in ((Q(0), grid[0]), (Q(3, 4*n), grid[3]),
                                      (Q(1, 4), grid[-1]), (acb(0, 1), acb(sine))):
                    value = acb(0)
                    for i, j, sigma in product((1, -1), repeat=3):
                        term = PairTerm(v, i, j, sigma)
                        energy = pair_energy(axes, (term,), y, eps, tau)
                        weight = -i*j*sigma/(4*arb.pi()*acb(0, 1)*v)
                        value += weight * decay(energy)
                    self.assertLess(abs(value-damping*expected), Q(1, 1 << 160))

    def test_gram_completion_all_signs(self):
        points = ((-1, 3), (0, -1), (Q(1, 7), Q(-2, 5)))
        for fine1, fine2 in product((False, True), repeat=2):
            axes = (Window(Q(-1, 2), Q(1), fine1), Window(Q(3, 2), Q(3, 2), fine2))
            for i, j, sigma in product((1, -1), repeat=3):
                for v, eps, tau in ((Q(1, 16), Q(2), Q(1, 4)),
                                    (Q(4, 5), Q(129, 64), Q(0)),
                                    (Q(3, 7), Q(2), Q(3, 16))):
                    terms = (PairTerm(v, i, j, sigma),)
                    form = complete_square(axes, terms, eps, tau)
                    self.assertGreater(form.gram[0, 0], 0)
                    self.assertGreater(form.gram.det(), 0)
                    for y in (*points, form.center):
                        self.assertEqual(form.energy(y), pair_energy(axes, terms, y, eps, tau))

    def test_rectangular_embedding_two_pairs(self):
        axes = (Window(Q(-1, 2), Q(2), False), Window(Q(3, 2), Q(1), True, -1),
                Window(Q(-3, 2), Q(1, 2), True), Window(Q(-1, 2), Q(3), False))
        terms = (PairTerm(Q(1, 3), -1, -1, -1), PairTerm(Q(3, 5), 1, -1, 1))
        epsilon, tau = Q(129, 64), Q(1, 4)
        form = complete_square(axes, terms, epsilon, tau)
        matrix = ((Q(1, 5), Q(-2, 3), Q(2, 9), Q(1, 4)),
                  (Q(4, 7), Q(1, 8), Q(3, 4), Q(-5, 7)))
        linear = (Q(-2, 5), Q(1, 4), Q(3, 8), Q(-11, 17))
        rate = Q(5, 2)
        basis, shift, xi = lattice_inputs(form, matrix, linear, rate)
        self.assertEqual(len(basis), 6)
        self.assertGreater(len(shift), 6)
        self.assertEqual(len(shift), len(xi))
        for x, ell in (((0, 0), (1, 0, 0, -1)), ((2, -1), (0, 1, -1, 2)),
                       ((-2, -1), (4, 3, -5, 2))):
            self.assertEqual(form.energy(ell), pair_energy(axes, terms, ell, epsilon, tau))
            point = tuple(t+dot(x+ell, col) for t, col in zip(shift, zip(*basis)))
            residual = tuple(t-l-dot(x, col) for t, l, col in zip(ell, linear, zip(*matrix)))
            self.assertEqual(dot(xi, point), -dot(form.center, residual))
            expected = rate**2*dot(x, x) + dot(residual, action(form.gram.inv(), residual))
            self.assertEqual(dot(point, point), expected)

    def test_shell_and_negative_delta(self):
        with ctx.workprec(200):
            primary = shell_example()
            axes = (Window(Q(-1, 2), Q(1), False), Window(Q(3, 2), Q(3, 2), False))
            terms = (PairTerm(Q(1, 16), -1, -1, 1),)
            form = complete_square(axes, terms, Q(2), Q(1, 4))
            self.assertEqual(form.delta, Q(-2032, 65541))
            data = (axes, terms, Q(2), Q(1, 4), ((Q(1, 3), Q(-1, 4)),), (Q(1, 7), Q(2, 5)))
            for result, direct in (primary, (shell(*data), direct_ball(*data))):
                self.assertTrue(result.contains(direct))
                self.assertGreater(abs(direct.imag), Q(1, 100))
                self.assertLess(abs(result-direct), Q(1, 1 << 45))

    def test_sparse_signed_increments(self):
        # A small Smolyak instance. Close the last difference with the
        # exact CDF value to measure all dropped increments on this point.
        with ctx.workprec(192):
            axes = (Window(Q(-1, 2), 2, False), Window(Q(3, 2), 2, True, -1),
                    Window(Q(1, 2), 3, False), Window(Q(-1, 2), Q(3, 2), True))
            y = (0, 1, 1, 0)
            deltas, truths = [], []
            for k in (0, 2):
                pair, point = axes[k:k+2], y[k:k+2]
                truth = prod(w.value(t) for w, t in zip(pair, point))
                norms = sum(w.z(t)**2 for w, t in zip(pair, point))
                damp = decay(2*norms)
                values = [real_pair_grid(pair, point, midpoint_rule(n, 3), 1, Q(1))[1]
                          for n in (4, 8, 16)] + [truth]
                truths.append(damp*truth)
                deltas.append([damp*(v-u) for v, u in zip(values, [0]+values[:-1])])
            costs = (0, 8, 16, 32)
            kept, lost = arb(0), arb(0)
            for a, b in product(range(4), repeat=2):
                part = deltas[0][a]*deltas[1][b]
                if costs[a]+costs[b] <= 16:
                    kept += part
                else:
                    lost += abs(part)
            self.assertLess(abs(kept-prod(truths)), lost.upper()+Q(1, 1 << 145))
            self.assertLess(lost, Q(1, 1 << 32))
            self.assertGreater(lost, 0)

    def test_damped_lattice_continuation(self):
        with ctx.workprec(200):
            value, reference, bound = lattice_pair()
            self.assertTrue(value.contains(reference))
            self.assertLess(bound, Q(1, 1 << 40))
            self.assertLess(abs(value-reference), Q(1, 1 << 40))
            self.assertGreater(abs(reference.imag), Q(1, 100))

    def test_infinite_common_epsilon(self):
        with ctx.workprec(200):
            result, direct, bound, tail = infinite_epsilon()
            self.assertTrue(result.contains(direct))
            self.assertLess(abs(result-direct), Q(1, 1 << 47))
            self.assertLess(bound, Q(1, 1 << 48))
            self.assertLess(tail, Q(1, 1 << 2000))
            self.assertGreater(abs(direct.imag), Q(1, 10))

    def test_joint_continuation(self):
        with ctx.workprec(256):
            r = finite_example()
            self.assertLess(r.tau_error, r.tau_bound)
            self.assertLess(r.tau_bound, Q(1, 1 << 120))
            self.assertLess(r.epsilon_error, r.epsilon_bound)
            self.assertLess(r.joint_error, r.joint_bound)
            self.assertLess(r.joint_bound, Q(1, 1 << 80))
            self.assertLess(r.quadrature_error, Q(1, 1 << 40))
            self.assertGreater(abs(r.local_cdf.real), Q(1, 100))
            self.assertGreater(abs(r.local_cdf.imag), Q(1, 100))


if __name__ == "__main__":
    unittest.main()
