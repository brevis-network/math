"""Test the composition of the signed groups and the two continuations."""

from collections import Counter
from itertools import product
import unittest

from flint import acb, arb, ctx, fmpq as Q, fmpq_mat

from pair_geometry import Form, PairTerm, Window, complete_square, interpolation
from paired import (PairedLog, PairSchedule, even_digits, increments, integrate,
                    inverse_ipi, paired_sum, real_sample, sparse_indices)


def reference():
    """Direct finite sum for one deliberately small quadrature schedule.

    There is one midpoint, v=1/2, so A=4/5 and B=3/5. Linear extrapolation
    to i assigns weights 1-4i and 4i to tau=0 and 1/4. The first cancels
    in the sine difference, leaving 4*sinh(pi*A*B*u*v/2)/pi. Linear
    extrapolation to zero in epsilon gives the two weights 129 and -128.
    No theta function, matrix completion, or interpolation code is used.

    Here tau <= 1/4 and epsilon >= 2 give Q_tau >= r^2 - 1. An omitted
    coordinate is at least 8 away from each endpoint, widths are <= 1.
    For either axis its omitted mass is at most 4 exp(-64 pi), and the
    other axis has mass <= 2. Including exp(pi), nine groups, eight sine
    terms, three x values and the two weight sums (<= 257 and 9) gives
    a total truncation error < 2^-240.
    """
    p = arb.pi()
    a, b = Q(4, 5), Q(3, 5)
    total = acb(0)

    def local(y):
        z = y+Q(1, 2)
        yield z, z-1, 1
        yield 2*z, z, 1
        yield 2*(z-1), z-1, -1

    for y, z in product(range(-8, 10), repeat=2):
        wave = sum((acb(2*(Q(x*y, 3)+Q(x*z, 5)+Q(2*y, 5)+Q(z, 4))).exp_pi_i()
                    for x in (-1, 0, 1)), acb(0))
        for (u, u1, s), (v, v1, t) in product(local(y), local(z-1)):
            r = p*(u*u+v*v)
            damping = 129*(-2*r).exp()-128*(-Q(129, 64)*r).exp()
            def term(i, j):
                return (-p*a*a*(i*i+j*j)).exp()*(p*a*b*i*j/2).sinh()
            total += wave*s*t*damping*(term(u, v)-term(u, v1) -
                                      term(u1, v)+term(u1, v1))*4/p
    return total


def reduced_example():
    """Exercise every loop with scaled parameters, without claiming a DLP bound."""
    plan = PairSchedule(8, 1, 0, 1, 1, 1, 1, 1, 96, 96, 96)
    matrix = ((Q(1, 3), Q(1, 5)),)
    linear = (Q(2, 5), Q(1, 4))
    stats = Counter()
    z = paired_sum(matrix, linear, ((0, 1), (1, 2)), 1, plan, False, stats)
    with ctx.workprec(192):
        direct = reference()
        difference = abs(acb(*z)-direct)
        if not difference < Q(1, 1 << 70):
            raise AssertionError((z, direct, difference))
        print("Scaled two-coordinate expression:", acb(*z).str(32))
        print("Direct comparison:", direct.str(32))
        print("Difference:", difference.str(8), dict(stats))
    return stats


class PairedTests(unittest.TestCase):
    def test_even_dimension(self):
        for n in (*range(3, 400), 12345, 10**12):
            d = even_digits(n)
            self.assertTrue(2 <= d <= n and not d % 2)
            self.assertLess(3*(d-2)**2*(n-1).bit_length(), 8*n)
            self.assertGreaterEqual(3*d*d*(n-1).bit_length(), 8*n)
        for d in (2, 8, 10):
            plan = PairSchedule.proof(10, d)
            self.assertEqual(plan.sparse_budget, (10+9*d) << 20)
            self.assertEqual(plan.tau_degree*6+4, plan.node_bits)
            for length in (1, 3, 4, 7, 8, 100, 2**90+1):
                width = Q(length, 1 << plan.levels(length))
                self.assertTrue(Q(1, 128) < width <= Q(1, 64))

    def test_indices_and_increments(self):
        for h in (0, 1, 2, 3, 4):
            choices = {t for t in product((2, 4, 8, 16), repeat=h)
                       if sum(a for a in t if a > 2) <= 19}
            got = list(sparse_indices(h, 2, 19))
            self.assertEqual(len(got), len(choices))
            self.assertEqual(set(got), choices)
        # Integrating a polynomial of degree <4 gives identical results at
        # orders 4 and 8. Undo the 1/(4v) prefactor before checking it.
        for order in (4, 8):
            entries = [(term.node, w) for term, w in increments(order, 4, 5)
                       if (term.left, term.right, term.sigma) == (1, 1, 1)]
            for j in range(4):
                value = sum(4*v*w*v**j for v, w in entries)
                self.assertEqual(value, Q(1, j+1) if order == 4 else 0)

    def test_exact_continuations(self):
        for k in (1, 2, 8, 24):
            for args, expected in (((Q(0), Q(1, 4*k), k, True),
                                   ((1, 0), (0, 1), (-1, 0), (0, -1))[k % 4]),
                                  ((Q(2), Q(1, 64*k), k, False), (0, 0))):
                self.assertEqual(integrate(interpolation(*args), lambda t: (t**k, 0)),
                                 expected)
        with ctx.workprec(180):
            for k in range(1, 12):
                value = acb(*inverse_ipi(k, 110))
                self.assertLess(abs(value-acb(0, arb.pi())**(-k)), Q(1, 1 << 110))

    def test_integer_negative_delta(self):
        axes = (Window(Q(-1, 2), 1, False), Window(Q(1, 2), 1, False))
        form = complete_square(axes, (PairTerm(Q(1, 2), -1, -1, 1),), 2, Q(1, 4))
        # Exercise both signs of delta with a small rational rectangular basis.
        for delta in (Q(-1, 8), Q(3, 4)):
            f = Form(fmpq_mat([[2, 1], [1, 2]]), tuple(w.endpoint for w in axes), delta)
            args = f, (), (Q(1, 3), Q(1, 5)), 1, 6, 44
            a, b = real_sample(*args, True), real_sample(*args, False)
            self.assertLess(sum(abs(x-y) for x, y in zip(a, b)), Q(1, 1 << 43))
        self.assertGreater(form.gram.det(), 0)

    def test_discrete_log_search(self):
        for p, g, h, expected in ((2, 1, 1, 0), (3, 1, 2, None), (5, 2, 3, 3),
                                  (7, 2, 4, 2), (7, 2, 3, None)):
            solver = PairedLog(p, g, h)
            self.assertEqual(solver.solve(), expected)
            if p >= 5:
                self.assertGreater(solver.stats["short_boxes"], 0)
                self.assertEqual(solver.stats["paired_boxes"], 0)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--composed"]:
        if reduced_example() != dict(theta=576, nodes=576, real_balls=288,
                                     sine_terms=144, groups=9):
            raise AssertionError("unexpected number of quadrature terms")
    else:
        unittest.main()
