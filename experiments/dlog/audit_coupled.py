"""Independent checks for four-dimensional cells with two long axes.

Compare exact modular Taylor integration with a series in the imaginary
cross term alone. Each coefficient of the latter is a product of two
one-dimensional Acb quadratures after analytical integration in the
two auxiliary half-line variables.
"""

from itertools import islice, product

from flint import acb, arb, ctx, fmpq as Q

from accelerated import contribution, leaves
from continuous_prefix import continuous_axes, subdivide
from dlog import Precision


def samples():
    """Use level seven on lengths 257 and 263, at b=14 and delta=3."""
    params = Precision(14, 2)
    x, y = (tuple(islice(continuous_axes(0, length, params), 25, 29))
            for length in (257, 263))
    for i, j, offset in product(range(4), range(4), (0, 3)):
        target = ((0, 3), (offset, offset+3))
        axes = next(row for row in subdivide((x[i], y[j]), params)
                    if all(a.spans == target for a in row))
        candidates = leaves(((Q(1, 3),),), (Q(1, 5),), axes, 4)
        yield i, j, offset, max(candidates, key=lambda t: t.real[0][0])


def check_form(term, offset):
    """Verify the factorization and the uniform bound Re(q) <= 0."""
    r, im = term.real, term.imag
    if (len(r) != 5 or not im[1][3] or
            any(r[i][j] for i in (1, 2) for j in (3, 4)) or
            any(im[i][j] for i in range(5) for j in (2, 4)) or
            im[1][1] or im[3][3]):
        raise ArithmeticError("unexpected two-axis coupling")
    # At fixed moving coordinates the maximum occurs at both auxiliary
    # coordinates zero. The remaining two real quadratics separate.
    upper = r[0][0]
    for k in (1, 3):
        if (r[0][k+1], r[k][k+1], r[k+1][k+1]) != (-offset, -3, -3):
            raise ArithmeticError("unexpected half-line penalty")
        if r[k][k] >= 0:
            raise ArithmeticError("expected a concave real part")
        u = max(Q(0), min(Q(1), -r[0][k]/r[k][k]))
        upper += (r[k][k]*u+2*r[0][k])*u
    if upper > 0:
        raise ArithmeticError("positive real exponent")


def degree_and_tail(radius, bits):
    """Bound exp(z) - E_(k-1)(z) by radius**k/k! on the left half-plane."""
    target = Q(1, 1 << bits)
    lo, hi = 0, 1

    def tail(k):
        return radius**k/arb.fac_ui(k)

    while not tail(hi) < target:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if tail(mid) < target:
            hi = mid
        else:
            lo = mid
    return hi-1, tail(hi)


def reference(term, offset, bits):
    """Expand only 2*pi*i*c*(u-1/2)*(t-1/2), of norm at most pi*abs(c)/2."""
    check_form(term, offset)
    r, im, pi = term.real, term.imag, arb.pi()
    c = im[1][3]
    degree, tail = degree_and_tail(pi*abs(c)/2, bits)
    a = (pi/3).sqrt()
    factor = arb(3).sqrt()/6

    def axis(k, j):
        # Restore the square (offset+3*u+3*v)^2/3, then integrate its
        # Gaussian analytically in v. Each remaining integrand is entire.
        quadratic = pi*(r[k][k]+3)
        linear = pi*acb(2*(r[0][k]+offset), 2*im[0][k]+c)

        def integrand(u, _):
            z = offset+3*u
            weight = (a*(z+3)).erf() - (a*z).erf()
            return ((quadratic*u+linear)*u).exp() * (u-Q(1, 2))**j * weight
        return factor*acb.integral(integrand, 0, 1)

    scale = acb(1)
    answer = acb(0)
    for j in range(degree+1):
        answer += scale*axis(1, j)*axis(3, j)
        scale *= acb(0, 2*pi*c)/(j+1)
    constant = acb(r[0][0]+Q(2*offset**2, 3), im[0][0]-c/2)
    answer *= (pi*constant).exp()
    error = arb(0, tail.upper())
    result = (answer+acb(error, error)) * term.sign*acb(2*term.phase).exp_pi_i()/arb(term.den).sqrt()
    if not result.is_finite():
        raise ArithmeticError("reference quadrature failed")
    return result, degree


def audit():
    with ctx.workprec(480):
        for i, j, offset, term in samples():
            check_form(term, offset)
            height = sum(abs(v) for form in (term.real, term.imag) for row in form for v in row)
            degree, _ = degree_and_tail(arb.pi()*height, 352)
            x, y = contribution(term, degree, 480, 320)
            value = acb(x, y)/(1 << 320)
            oracle, order = reference(term, offset, 352)
            error = abs(value-oracle)
            if not error < Q(1, 1 << 280):
                raise ArithmeticError(("coupled cell mismatch", i, j, offset, error))
            print("axes", i, j, "offset", offset, "sign", term.sign, "cross", term.imag[1][3],
                  "degree", degree, "cross degree", order,
                  "absolute discrepancy bound", error.upper().str(10), flush=True)


if __name__ == "__main__":
    audit()
