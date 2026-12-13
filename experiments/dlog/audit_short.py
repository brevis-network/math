"""High-precision check of a central-difference interval approximation.

Tests one axis, including the rational central difference at spacing
2^(-6m). All comparisons use Arb enclosures and exact integer weights.
"""

import argparse
from math import factorial, lcm

from flint import arb, ctx, fmpq as Q, fmpz_poly


def midpoint_weights(m):
    """Integrate on [0,2m] and normalize by length, using odd integer nodes."""
    if m < 1:
        raise ValueError("positive order required")
    nodes = tuple(2*j+1 for j in range(m))
    t = fmpz_poly([0, 1])
    all_roots = fmpz_poly([1])
    for x in nodes:
        all_roots *= t-x
    denominator = lcm(*range(1, m+1))
    moments = [(2*m)**k*(denominator//(k+1)) for k in range(m)]
    values = []
    for j, x in enumerate(nodes):
        q, r = divmod(all_roots, t-x)
        if not r.is_zero():
            raise ArithmeticError("inexact node division")
        a = sum(q[k]*moments[k] for k in range(m))
        b = denominator*(-1)**(m-1-j)*factorial(j)*factorial(m-1-j) << (m-1)
        values.append(Q(a, b))
    if values != values[::-1] or sum(values) != 1:
        raise ArithmeticError("incorrect constant or symmetry")
    for k in sorted({1, 2, 3, m-4, m-3, m-2, m-1} & set(range(m))):
        if (k+1)*sum(w*x**k for w, x in zip(values, nodes)) != (2*m)**k:
            raise ArithmeticError("failed exact moment")
    return tuple(values)


def check(b=5):
    if b < 4:
        raise ValueError("use b >= 4")
    m = 64*b
    weights = midpoint_weights(m)
    # Arbitrarily narrow but rational reciprocal pi from a certified floor.
    with ctx.workprec(12*m+48):
        inverse = ((arb(2)**(12*m))/arb.pi()).floor().unique_fmpz()
        if inverse is None:
            raise ArithmeticError("unable to certify the reciprocal")
    with ctx.workprec(10*m):
        pi = arb.pi()
        h = arb(2)**(-6*m)
        inv_pi = arb(inverse)/(arb(2)**(12*m))
        local = tuple(arb(w)/64 for w in weights)

        def integrate(z, coarse):
            acc = arb(0)
            for j in range(0 if coarse else 32, 64):
                for i, w in enumerate(local):
                    u = arb(j*(2*m)+2*i+1)/(128*m)
                    if coarse:
                        term = (-pi*(z-u)**2).exp()
                    else:
                        v = z*u
                        term = ((-pi*(v-h)**2).exp()-(-pi*(v+h)**2).exp())/(4*u*h)
                    acc += w*term
            return acc if coarse else inv_pi*acc

        levels = (4*m-1).bit_length()
        levels = (levels+1)//2
        # For the singleton {0}, the two endpoints are -1/2 and 1/2.
        # At zero the fine increments at the endpoints are opposites.
        z = [1 << j for j in range(levels)]
        fine = {x: integrate(arb(x), False) for x in z}
        for x in z:
            actual = ((pi.sqrt()*x).erf()-(pi.sqrt()*(arb(x)/2)).erf())/2
            if not abs(fine[x]-actual) < arb(2)**(-m):
                raise AssertionError("fine increment mismatch")
        center = integrate(arb(1)/2, True)+2*sum(fine.values())
        outside = integrate(arb(3)/2, True)+sum(integrate(arb(3*x), False)-fine[x] for x in z)
        errors = (abs(center-1), abs(outside))
        if not all(err < arb(2)**(-m) for err in errors):
            raise AssertionError("window failed to reach its target")
        mass = sum(map(abs, weights))
        print("m", m, "levels", levels, "central difference spacing 2^", -6*m)
        print("maximum denominator bits", max(int(w.q).bit_length() for w in weights))
        print("absolute weight sum below 2^", (int(mass.p)//int(mass.q)).bit_length())
        print("error bounds at y=0,1", *(x.upper().str(8) for x in errors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--b", type=int, default=5)
    check(parser.parse_args().b)
