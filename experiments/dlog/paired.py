"""Deterministic discrete logarithms using paired integrals and integer balls.

The conservative long-interval schedule is written out to make all
reductions reproducible. It has very large constants. Use --schedule to
inspect the parameters without creating any quadrature tables. For short
boxes the program sums y exactly and still uses x-shell interpolation.

    python3 paired.py 7 2 4 --trace
    python3 paired.py 11 2 7 --schedule
"""

import argparse
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import product
from math import prod

from flint import arb, ctx, fmpq as Q

from ball import (BallLog, Shape, SamplePlan, ceil_sqrt_ratio, nearest_dyadic,
                  sample_nodes)
from dlog import Precision, ceil_log2
from duplication import orbit, theta_fixed, theta_interval
from dyadic import gaussian_fixed, inverse_sqrt, pi_fixed, round_ratio
from pair_geometry import (PairTerm, complete_square, interpolation, lattice_inputs,
                           midpoint_rule, windows)


def even_digits(n):
    if n < 3:
        raise ValueError("use the direct solver for p <= 3")
    d = ceil_sqrt_ratio(8*n, 3*ceil_log2(n))
    return d + (d % 2)


@dataclass(frozen=True)
class PairSchedule:
    """Only proof() is used for logarithms. Small test schedules are local."""
    b: int
    m: int
    sparse_budget: int
    panels: int
    first_order: int
    epsilon_degree: int
    tau_degree: int
    shell_b: int
    node_bits: int
    term_bits: int
    group_bits: int

    @classmethod
    def proof(cls, b, d):
        if b < 1 or d <= 0 or d % 2 or d > b:
            raise ValueError("expected positive b and even d <= b")
        m = 32*(b+1)
        lam = b+d*ceil_log2(m)
        budget = (1 << 20)*lam
        return cls(b, m, budget, 1 << 14, 64, 8192*lam, 64*budget,
                   512*budget, 384*budget+4, 30*budget, 100*lam)

    def levels(self, length):
        log_a = (ceil_log2(self.m)+1)//2
        return 1+log_a+ceil_log2(length)


def numerators(z, bits):
    return tuple(round_ratio(int(t.p) << bits, int(t.q)) for t in z)


def dyadic(z, bits):
    return tuple(Q(t, 1 << bits) for t in numerators(z, bits))


def times(w, z):
    return w[0]*z[0]-w[1]*z[1], w[0]*z[1]+w[1]*z[0]


def integrate(nodes, evaluate):
    """Rational complex linear combination at a common extrapolation target."""
    a = b = Q(0)
    for x, w in nodes:
        p, q = times(w, evaluate(x))
        a += p
        b += q
    return a, b


def sparse_indices(pairs, first, budget):
    """Depth-first enumeration. The first order is free on each axis."""
    if pairs < 0 or first <= 0 or budget < 0:
        raise ValueError("invalid sparse schedule")

    def visit(prefix, remaining):
        if len(prefix) == pairs:
            yield prefix
            return
        yield from visit(prefix+(first,), remaining)
        order = 2*first
        while order <= remaining:
            yield from visit(prefix+(order,), remaining-order)
            order *= 2
    yield from visit((), budget)


@lru_cache(maxsize=16)
def panel_rule(order):
    # Build just one panel. The templates for the other panels are translates.
    return midpoint_rule(order, 1)


def increments(order, first, panels):
    """One rational factor per term, with (pi*i)^-1 removed."""
    steps = ((order, 1),) if order == first else ((order, 1), (order//2, -1))
    for m, direction in steps:
        for panel in range(panels):
            for x, w in panel_rule(m):
                v = (panel+x)/panels
                coefficient = direction*w/(4*panels*v)
                for i, j, sigma in product((1, -1), repeat=3):
                    yield PairTerm(v, i, j, sigma), coefficient*(i*j*sigma)


def products(pairs, plan):
    """Use a stack of iterators, without storing Cartesian products."""
    for orders in sparse_indices(pairs, plan.first_order, plan.sparse_budget):
        def visit(terms, weight):
            if len(terms) == len(orders):
                yield terms, weight
                return
            order = orders[len(terms)]
            for term, factor in increments(order, plan.first_order, plan.panels):
                yield from visit(terms+(term,), weight*factor)

        yield from visit((), Q(1))


@lru_cache(maxsize=16)
def inverse_ipi(power, bits):
    """Dyadic (i*pi)^-power within 2^-bits, by one common approximation."""
    work = bits+ceil_log2(power+1)+6
    pi = Q(pi_fixed(work), 1 << work)
    t = 1/(pi**power)
    a, b = ((t, 0), (0, -t), (-t, 0), (0, t))[power % 4]
    return dyadic((Q(a), Q(b)), bits+2)


def real_sample(form, matrix, linear, rate, b, bits, integer):
    """Evaluate a shell-generating series to absolute error < 2**-bits."""
    basis, shift, xi = lattice_inputs(form, matrix, linear, Q(rate))
    u = orbit(basis, shift).mass_bits
    work = bits+u+20*b+16
    if not integer:
        try:
            with ctx.workprec(work+48):
                pre = (-arb.pi()*form.delta).exp()/arb(form.gram.det()).sqrt()
                value = pre*theta_interval(basis, shift, xi, work)
                return tuple(Q(nearest_dyadic(t, bits+4), 1 << (bits+4))
                             for t in (value.real, value.imag))
        except ArithmeticError:
            pass
    # exp(-pi*delta) may exceed 1. For a negative delta the denominator
    # of the reciprocal is at least 2^(-14b). Allow the two extra factors
    # of 2^(14b) and the bound 2^(3b) for the inverse square root.
    p = work+48*b+16
    factor = Q(gaussian_fixed(abs(form.delta), p), 1 << p)
    if form.delta < 0:
        factor = 1/factor
    factor *= Q(inverse_sqrt(form.gram.det(), p), 1 << p)
    z = theta_fixed(basis, shift, xi, work)
    return dyadic(tuple(factor*Q(t, 1 << work) for t in z), bits+4)


def real_ball(axes, terms, epsilon, tau, matrix, linear, N, plan, integer, stats):
    """Compute Psi(tau) for real epsilon, tau with one integer-ball extraction."""
    form = complete_square(axes, terms, epsilon, tau)
    shell = SamplePlan.make(N, plan.shell_b)
    _, weights = sample_nodes(N, plan.shell_b, integer)
    a = b = Q(0)
    for j, weight in enumerate(weights):
        x, y = real_sample(form, matrix, linear, shell.start+j, plan.b,
                           shell.precision, integer)
        a += weight*x
        b += weight*y
        stats["theta"] += 1
        stats["nodes"] += 1
    stats["real_balls"] += 1
    return dyadic((a, b), plan.node_bits)


def paired_sum(matrix, linear, box, N, plan, integer, stats):
    """Evaluate paired integrals with both common parameters and all signed groups.

    A low-order plan may also be used in local tests. Such plans compute
    the corresponding finite expression and are not a certified DLP mode.
    """
    d = len(linear)
    if d != len(box) or not d or d % 2 or any(len(row) != d for row in matrix):
        raise ValueError("expected an even number of y coordinates")
    if N < 0 or any(lo >= hi for lo, hi in box):
        raise ValueError("expected a nonempty box and nonnegative radius squared")
    h = d//2
    power = inverse_ipi(h, plan.term_bits)
    tau_rule = interpolation(Q(0), Q(1, 4*plan.tau_degree), plan.tau_degree, True)
    eps_rule = interpolation(Q(2), Q(1, 64*plan.epsilon_degree), plan.epsilon_degree, False)
    groups = (windows(lo, hi-lo, plan.levels(hi-lo)) for lo, hi in box)
    re = im = 0
    for axes in product(*groups):
        sign = prod(w.sign for w in axes)

        def damped(eps):
            a = c = 0
            for terms, weight in products(h, plan):
                def real(tau):
                    return real_ball(axes, terms, eps, tau, matrix, linear,
                                     N, plan, integer, stats)
                wave = integrate(tau_rule, real)
                z = times(power, wave)
                x, y = numerators((weight*z[0], weight*z[1]), plan.term_bits)
                a += x
                c += y
                stats["sine_terms"] += 1
            return Q(a, 1 << plan.term_bits), Q(c, 1 << plan.term_bits)

        # Damping is extrapolated only after recombining the endpoint
        # differences. Individual CDFs do not decay on both sides.
        x, y = numerators(integrate(eps_rule, damped), plan.group_bits)
        re += sign*x
        im += sign*y
        stats["groups"] += 1
    return Q(re, 1 << plan.group_bits), Q(im, 1 << plan.group_bits)


def paired_frequency(matrix, linear, box, N, b, stats, *, integer=False):
    plan = PairSchedule.proof(b, len(linear))
    z = paired_sum(matrix, linear, box, N, plan, integer, stats)
    stats["frequencies"] += 1
    return numerators(z, 24*b+2)


class PairedLog(BallLog):
    """Asymmetric lifts with even y dimension and the paired long-box sum."""

    def __init__(self, p, g, h, *, integer=False):
        shape = None
        if p >= 5:
            shape = replace(Shape.default(p), digits=even_digits(ceil_log2(p)))
        super().__init__(p, g, h, shape=shape, integer=integer)

    def _one_frequency(self, matrix, linear, box, N, b):
        # Exact short-y summation costs at most (64 ceil(log2(b+1)))**d.
        if all(hi-lo <= Precision(b, len(linear)).first for lo, hi in box):
            self.stats["short_boxes"] += 1
            return super()._one_frequency(matrix, linear, box, N, b)
        self.stats["paired_boxes"] += 1
        return paired_frequency(matrix, linear, box, N, b, self.stats, integer=self.integer)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--integer", action="store_true", help="fixed-point elementary functions")
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--schedule", action="store_true",
                        help="print the long-box schedule for b=n+2 without solving")
    args = parser.parse_args()
    if args.schedule:
        if args.p < 5:
            print("direct branch for p <= 3")
        else:
            n = ceil_log2(args.p)
            d = even_digits(n)
            print(f"n={n}, d={d}, nominal b={n+2}")
            print(PairSchedule.proof(n+2, d))
        return
    solver = PairedLog(args.p, args.g, args.h, integer=args.integer)
    answer = solver.solve()
    if args.trace:
        print(solver.shape)
        for c, k, n, h, count in solver.trace:
            print(f"center={c}, rank={k}, radius2={n}, target={h}, matches={count}")
        print(dict(sorted(solver.stats.items())))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
