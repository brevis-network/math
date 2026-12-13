"""Independent small-example certificate for a paired discrete logarithm.

This audit retains both extrapolations and the paired quadrature.
It changes the order of summation at a finite set of y points, using the
Newton form of the exact same extrapolation. It directly certifies the L1
distance of the resulting finite weight array to the desired box. Only
the x variable uses theta duplication. This is a verification experiment,
not a way to implement the asymptotic cost bound on long axes.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
import sys

from flint import acb, arb, arb_poly, ctx, fmpq as Q

from ball import BallLog, Shape
from dlog import positive_log_table
from duplication import theta_interval
from pair_geometry import AB, interpolation, midpoint_rule, windows


def continuation(degree, imaginary):
    """Newton polynomial for equidistant interpolation of t -> exp(b*t).

    At the target the node index is 4*i*degree for tau, -128*degree for
    epsilon. For geometric data z**k, Newton's forward differences are
    (z-1)**j. The epsilon variable uses 1-z to keep positive coefficients.
    """
    if not imaginary:
        return arb_poly([comb(128*degree+j-1, j) for j in range(degree+1)])
    c = acb(1)
    coeffs = [c]
    for j in range(1, degree+1):
        c = c*acb(1-j, 4*degree)/j
        coeffs.append(c)
    return arb_poly([v.real for v in coeffs]), arb_poly([v.imag for v in coeffs])


def check_newton(tau_degree, epsilon_degree):
    """Check both Newton evaluations against exact rational Lagrange weights."""
    degree = max(epsilon_degree, tau_degree)
    with ctx.workprec(14*degree+512):
        pi = arb.pi()
        for imag, d, slopes in ((True, tau_degree, (-21, 2, 36)),
                                (False, epsilon_degree, (-23, -5, -1))):
            start = Q(0 if imag else 2)
            step = Q(1, (4 if imag else 64)*d)
            grid = interpolation(start, step, d, imag)
            newton = continuation(d, imag)
            for a in slopes:
                slope = pi*a
                direct = sum((acb(*w)*(x*slope).exp() for x, w in grid), acb(0))
                dz = (step*slope).expm1()
                if imag:
                    probe = acb(newton[0](dz), newton[1](dz))
                else:
                    probe = acb((start*slope).exp()*newton(-dz))
                assert direct.overlaps(probe)
                assert abs(direct-probe) < Q(1, 1 << 150)
    print("Newton vs. rational Lagrange, 6 sample differences < 2^-150")


def paired_weights(box, stats, *, order=24, panels=40, tau_degree=240,
                   epsilon_degree=256, radius=5):
    """Compute finite paired weights before the phase and the x-ball."""
    pi = arb.pi()
    tau_re, tau_im = continuation(tau_degree, True)
    eps = continuation(epsilon_degree, False)
    rule = []
    for v, w in midpoint_rule(order, panels):
        a, b = AB(v)
        rule.append((-pi*a*a, pi*a*b/(2*tau_degree), w/(4*pi*v)))

    @lru_cache(None)
    def damp(norm_sq):
        e = -pi*norm_sq
        return (2*e).exp()*eps(-(e/(64*epsilon_degree)).expm1())

    @lru_cache(None)
    def factors(x):
        return tuple((s*x*x).exp() for s, _, _ in rule)

    @lru_cache(None)
    def sine_products(xy):
        stats["positive_products"] += 1
        stats["quadrature_nodes"] += len(rule)
        terms = []
        for _, slope, w in rule:
            a = (slope*xy).expm1()
            b = -a/(1+a)
            # (P(+lambda)-P(-lambda))/i with target tau=i.
            terms.append(w*acb(tau_im(a)-tau_im(b), tau_re(b)-tau_re(a)))
        return tuple(terms)

    @lru_cache(None)
    def quadrant(x, y):
        if not x:
            return acb(0)
        stats["xy_pairs"] += 1
        return sum((a*b*v for a, b, v in zip(factors(x), factors(y),
                    sine_products(x*y), strict=True)), acb(0))

    def local(x, y):
        value = quadrant(*sorted((abs(x), abs(y))))
        return -value if x*y < 0 else value

    def axis(lo, hi):
        length = hi-lo
        levels = (8*length-1).bit_length()
        for w in windows(lo, length, levels):
            L = int((w.endpoint-radius*w.width).ceil())
            H = int((w.endpoint+radius*w.width).floor())
            for i in range(L, H+1):
                z = w.z(i)
                yield i, z, w.argument(z, -1), w.sign

    values = {}
    for (i, x, x0, s), (j, y, y0, t) in product(*(axis(*a) for a in box)):
        if x*x+y*y > radius*radius:
            continue
        stats["window_points"] += 1
        value = (local(x, y) - local(x0, y) - local(x, y0) + local(x0, y0))
        values[i, j] = values.get((i, j), acb(0)) + s*t*damp(x*x+y*y)*value
    target = set(product(*(range(*a) for a in box)))
    assert target.issubset(values)
    error = sum((abs(value-int(y in target)) for y, value in values.items()), arb(0))
    stats["support"] += len(values)
    return values, error.upper()


BOX = ((0, 4), (0, 3))


def root(k, q):
    return acb(Q(2*k, q)).exp_pi_i()


class PairedCertificate(BallLog):
    """The standard signed search and streamed CRT, with a new residue check."""

    def __init__(self, g, h, weights, error):
        super().__init__(13, g, h, shape=Shape(1, 2, 2))
        assert self.boxes == (BOX,)
        self.weights = tuple(weights.items())
        self.error = error
        self.cache = {}
        self.logs = []
        self.worst = arb(0)
        self.signed = []

    def witness(self, center, k, N, h):
        value = super().witness(center, k, N, h)
        self.signed.append((center, h, value))
        return value

    def shell(self, slope):
        # Two samples isolate the first two shells. The other shells
        # contribute at most 2*q**4/(1-q**5) for each q (before weighting).
        if slope in self.cache:
            return self.cache[slope]
        q0, q1 = ((-arb.pi()*j*j).exp() for j in (2, 3))
        values = (1-q1)/(q0-q1), (q0-1)/(q0-q1)
        total = acb(0)
        for j, q, w in zip((2, 3), (q0, q1), values, strict=True):
            z = theta_interval(((Q(j),),), (Q(0),), (slope/j,), 108, self.stats)
            tail = arb(0, (2*q**4/(1-q**5)).upper())
            total += w*(z+acb(tail, tail))
        self.cache[slope] = total
        return total

    def prime_residue(self, lift, N, W, r):
        assert W == N == 1 and len(lift.u) == 1
        q = r-1
        w, logs = positive_log_table(r, lift.bases())
        (a,), v = lift.logs_mod(r, logs)
        c = tuple((x+y) % q for x, y in zip(a, v, strict=True))
        roots = tuple(root(i, q) for i in range(q))
        shells = tuple(self.shell(Q(min(i, q-i), q)) for i in range(q))
        # The t=0 contribution uses the known cardinality 3*4*3.
        numerator = arb((r*q//2)*36)
        l1_error = arb(0)
        table = [(y0*a[0]+y1*a[1], y0*c[0]+y1*c[1], coeff)
                 for (y0, y1), coeff in self.weights]
        for t in range(1, q//2+1):
            neg = sum((pow(w, s, r)*roots[-s*t % q] for s in range(q)), acb(0))
            pos = sum((coeff*shells[t*i % q]*roots[t*j % q]
                       for i, j, coeff in table), acb(0))
            factor = 1 if 2*t == q else 2
            # Only the true box must have conjugate opposite frequencies.
            numerator += factor*(neg*pos).real
            l1_error += factor*abs(neg)*3*self.error
            self.stats["frequencies"] += 1
        enclosure = (numerator+arb(0, l1_error.upper()))/q
        final = enclosure.unique_fmpz()
        if final is None or not abs(enclosure-final) < Q(1, 4):
            raise ArithmeticError(("not certified", r, enclosure))
        self.worst = max(self.worst, abs(enclosure-final).upper())
        self.logs.append((r, lift, int(final)))
        self.stats["weighted"] += 1
        return int(final) % r

    def compare(self, answer):
        # These checks are performed only after the signed search returns.
        for r, lift, value in self.logs:
            base, = lift.u
            expected = 0
            for x, l, m in product(range(3), range(4), range(3)):
                term = (base[0]**x*lift.v[0])**l * (base[1]**x*lift.v[1])**m
                expected += term % r
            assert expected == value
        for slope, enclosure in self.cache.items():
            assert enclosure.overlaps(1+2*arb(2*slope).cos_pi())
        for center, k, N, h, count in self.trace:
            assert k == N == 1
            assert count == sum(pow(self.g, center+x, 13) == h for x in (-1, 0, 1))
        target = next((x for x in range(12) if pow(self.g, x, 13) == self.h), None)
        assert answer == target and self.logs


def main(*, exhaustive, tight):
    tau, eps, panels, radius = (308, 256, 64, 6) if tight else (240, 256, 40, 5)
    with ctx.workprec(420):
        stats = Counter()
        check_newton(tau, eps)
        weights, error = paired_weights(BOX, stats, tau_degree=tau, epsilon_degree=eps,
                                        panels=panels, radius=radius)
        print("weight array", dict(stats))
        print("box L1 error <=", error.str(12))
        assert error < Q(1, 10**11 if tight else 10**8)
        examples = ((2, 7), (3, 2))
        cases = product(range(1, 13), repeat=2) if exhaustive else examples
        checks = Counter()
        worst = arb(0)
        for g, h in cases:
            task = PairedCertificate(g, h, weights, error)
            answer = task.solve()
            task.compare(answer)
            if (g, h) in examples:
                print("p=13", "g", g, "h", h, "least", answer)
                print("center, target, signed witness", task.signed)
                print("weighted sum max absolute error <=", task.worst.str(12))
                print(dict(sorted(task.stats.items())))
            for key in ("queries", "frequencies", "theta", "weighted"):
                checks[key] += task.stats[key]
            checks["cases"] += 1
            checks["soluble"] += int(answer is not None)
            checks["nontrivial_balls"] += len(task.trace)
            checks["negative_witness"] += sum(x is not None and x < 0
                                                for _, _, x in task.signed)
            worst = max(worst, task.worst)
        assert checks["cases"] == (144 if exhaustive else 2)
        print("aggregate", dict(sorted(checks.items())))
        print("maximum error bound", worst.str(12))


if __name__ == "__main__":
    if set(sys.argv[1:]) - {"--all", "--tight"}:
        raise SystemExit("usage: python3 audit_paired_search.py [--all] [--tight]")
    main(exhaustive="--all" in sys.argv, tight="--tight" in sys.argv)
