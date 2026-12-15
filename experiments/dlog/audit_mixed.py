"""Enclose two complete mixed bilinear sums with a long x axis and y=1.

Use the production cell iterator, transformed lattice and quadratic forms.
The tail cutoffs below are specific to these two examples. We integrate
the v coordinate analytically and the t coordinate by Acb quadrature.
This independent audit bypasses the modular Taylor recurrence in the solver.
"""

from collections import Counter
from math import prod
import sys

from flint import acb, arb, ctx, fmpq as Q

from continuous_prefix import groups, slab_width
from accelerated import leaves
from audit_prefix import count_schedule
from dlog import Precision, ceil_log2
from theta_lattice import geometry


# Integer thresholds in the original integral variables and the lattice norm.
CUT = 12
RADIUS = 24
SMALL = 50


class _SingletonOnly(Precision):
    """Exercise continuous cells on every nonsingleton side in a small-field audit."""

    @property
    def first(self):
        return 1


def one_integral(term, x):
    """Integrate a unit cell of the homogeneous quadratic produced by leaves."""
    real, imag = term.real, term.imag
    c = [real[0][0], 2*real[0][1], real[1][1]]
    d = [imag[0][0], 2*imag[0][1], imag[1][1]]
    if x.fine:
        (lo, hi), (a, b) = x.spans
        h, w = hi-lo, b-a
        # Remove -(lo+a+h*u+w*v)^2/3 from the real part. The other
        # terms are independent of v. Check all quadratic coefficients.
        s = lo+a
        if (any(imag[2]) or
                real[2] != (-Q(s*w, 3), -Q(h*w, 3), -Q(w*w, 3))):
            raise ArithmeticError("unexpected v dependence")
        c = [z+Q(t, 3) for z, t in zip(c, (s*s, 2*s*h, h*h), strict=True)]
        scale = (arb.pi()/3).sqrt()
        prefactor = arb(3).sqrt()/(2*w)
    coeff = [arb.pi()*acb(a, b) for a, b in zip(c, d, strict=True)]

    def integrand(u, _):
        # exp and erf are entire in the integration variable.
        value = ((coeff[2]*u+coeff[1])*u+coeff[0]).exp()
        if x.fine:
            left = s+h*u
            value *= prefactor*(((left+w)*scale).erf()-(left*scale).erf())
        return value

    value = acb.integral(integrand, 0, 1)
    if not value.is_finite():
        raise ArithmeticError("quadrature failed")
    return value*acb(2*term.phase).exp_pi_i()*term.sign


def minimum_energy(term):
    """Exact lower bound for -Re(q) on the unit square or unit interval."""
    r = term.real
    if len(r) == 3 and any(c > 0 for c in r[2]):
        raise ArithmeticError("the energy should increase with v")
    # v=0 minimizes the energy. Minimize the remaining convex quadratic.
    a, b, c = -r[1][1], -r[1][0], -r[0][0]
    if a < 0:
        raise ArithmeticError("nonconvex energy")
    u = max(Q(0), min(Q(1), -b/a)) if a else Q(int(b < 0))
    result = (a*u+2*b)*u+c
    if result < 0:
        raise ArithmeticError("negative energy")
    return result


def omitted_mass(length, params, cut=CUT):
    """Bound the indicator error and the integral tail in the original sum."""
    pi = arb.pi()
    cutoff = 1 << ((params.width_bits+1)//2)
    depth = ceil_log2(2*cutoff*length)
    widths = [Q(length, 1 << j) for j in range(1, depth+1)]
    fine = pi/(4*widths[-1]**2)
    short = pi*(1 << (2*params.width_bits))
    dx = 2*(-fine).exp()/(1-(-8*fine).exp())
    dy = 2*(-short).exp()/(1-(-3*short).exp())
    masks = dx*(1+dy)+length*dy
    # The first quadrant mass with t+v >= cut equals the factor below.
    tail = arb(3).sqrt()/(2*pi)*(-pi*Q(cut**2, 3)).exp()
    eta = Q(1, 1 << params.width_bits)
    cells = (1+eta)*4*sum(1+s for s in widths)*tail
    return masks, cells


def retained_terms(length, alpha, beta, b, stats, bounds, *,
                   cut=CUT, radius=RADIUS, small=SMALL, force=False):
    """Stream the mixed terms and record all four omitted masses on exhaustion."""
    params = (_SingletonOnly if force else Precision)(b, 2)
    box = ((0, length), (1, 2))
    delta = slab_width(params)
    # If t+v<cut, both upper endpoints are at most cut+delta.
    # Hence every such point is covered by the joint index iterator.
    if (cut <= 0 or small < 0 or length <= params.first or
            2*(cut+delta)**2 > 1024*params.lam):
        raise ValueError("the mixed-axis or tail assumptions are violated")
    matrix, linear = ((alpha,),), (beta,)
    masks, lost_cells = omitted_mass(length, params, cut)
    lost_nodes = tiny = arb(0)
    for axes in groups(box, params, stats):
        x, y = axes
        if y.spans or not x.spans:
            raise ArithmeticError("expected one long axis")
        if x.fine and sum(lo for lo, hi in x.spans) >= cut:
            continue
        data = geometry(matrix, (x.width, y.width))
        factor = arb(y.width)*prod(hi-lo for lo, hi in x.spans)
        factor /= arb(prod(data.prefix_sq, start=Q(1))*(3 if x.fine else 1)).sqrt()
        margin = radius-x.spans[0][1]
        if margin <= 0:
            raise ArithmeticError("reference radius is too small")
        tail = (-arb.pi()*margin**2/2).exp()*prod(
            1+arb(2/h).sqrt() for h in data.gso[1])
        lost_nodes += factor*tail
        for term in leaves(matrix, linear, axes, radius**2, stats):
            if not (arb(term.den)*factor**2).contains(1):
                raise ArithmeticError("prefactor mismatch")
            minimum = minimum_energy(term)
            if minimum >= small:
                tiny += factor*(-arb.pi()*minimum).exp()
                stats["bounded_directly"] += 1
            else:
                stats["integrated"] += 1
                yield term, x, factor, minimum
    planned = count_schedule(box, params)
    if any(planned[key] != stats[key] for key in ("families", "subboxes")):
        raise ArithmeticError("the cell counts differ")
    bounds.update(masks=masks, lost_cells=lost_cells, lost_nodes=lost_nodes, tiny=tiny)


def evaluate(length, alpha, beta, b):
    stats, bounds = Counter(), {}
    answer = acb(0)
    for term, x, factor, _ in retained_terms(length, alpha, beta, b, stats, bounds):
        answer += factor*one_integral(term, x)
    error = arb(0, sum(bounds.values()).upper())
    value = answer+acb(error, error)
    return value, stats, bounds


def audit(large):
    if large:
        length, b = 2**31-1, 62
        alpha, beta = Q(1, length-1), Q(3, length-1)
    else:
        length, b = 257, 14
        alpha, beta = Q(1, 3), Q(1, 5)
    with ctx.workprec(192):
        enclosure, stats, bounds = evaluate(length, alpha, beta, b)
        # Make the reference interval narrower than the result being checked.
        with ctx.workprec(384):
            if large:
                # A complete period cancels, leaving the initial phase.
                reference = acb(2*beta).exp_pi_i()
            else:
                reference = sum(acb(2*(alpha*x+beta)).exp_pi_i() for x in range(length))
        difference = abs(enclosure-reference)
        if not enclosure.contains(reference) or not difference < Q(1, 1 << 90):
            raise ArithmeticError(("failed comparison", enclosure, reference, difference))
        print("length", length, "b", b, "alpha", alpha, "beta", beta)
        print("counts", dict(sorted(stats.items())))
        print("error bounds", {k: v.str(8) for k, v in bounds.items()})
        print("enclosure", enclosure.str(32))
        print("absolute discrepancy bound", difference.upper().str(12))


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--large"]):
        raise SystemExit("usage: python3 -B audit_mixed.py [--large]")
    audit("--large" in sys.argv)
