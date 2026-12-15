"""Check one shifted fine cell at the actual proof_degree and bit widths.

An independent closed form uses the complex error function twice after
integration by parts. The solver uses only its rational modular recurrence
and fixed-point elementary functions.
"""

import argparse
from hashlib import sha256
from itertools import islice

from flint import acb, arb, ctx, fmpq as Q

from accelerated import contribution, leaves, proof_degree
from continuous_prefix import axis_choices, continuous_axes, subdivide
from dlog import Precision
from dyadic import pi_fixed
from modular_faces import _Cube


def sample():
    """Level six, first endpoint, positive direction, second v slab."""
    params = Precision(14, 2)
    x = next(islice(continuous_axes(0, 257, params), 1+4*5, None))
    y = next(axis_choices((1, 2), params))
    axes = next(islice(subdivide((x, y), params), 1, None))
    candidates = leaves(((Q(1, 3),),), (Q(1, 5),), axes, 16)
    term, = (t for t in candidates if t.imag[0][1] == x.width)
    s = Q(257, 64)
    if (axes[0].spans != ((0, 3), (3, 6)) or x.width != s or
            term.phase != Q(1, 30) or term.sign != 1 or term.den != 1/(27*s*s) or
            term.real != ((-s*s/9-3, -3, -3), (-3, -3, -3), (-3, -3, -3)) or
            term.imag != ((0, s, 0), (s, 0, 0), (0, 0, 0))):
        raise ArithmeticError("unexpected transformed cell")
    return params, term


def independent():
    """Integrate exp(i*w*t) exp(-pi*(t+v)**2/3) on [0,3] x [3,6]."""
    s, pi = arb(Q(257, 64)), arb.pi()
    a = (pi/3).sqrt()
    iw = acb(0, 2*pi*s/3)
    # Primitive in t of exp(i*w*t) * erf(a*(t+c)).
    def primitive(t, c):
        first = (iw*t).exp() * (a*(t+c)).erf()
        second = (-iw*c - pi*s*s/3).exp() * (a*(t+c)-iw/(2*a)).erf()
        return (first-second)/iw

    integral = primitive(3, 6)-primitive(0, 6)-primitive(3, 3)+primitive(0, 3)
    return s/2 * (-pi*s*s/9).exp() * acb(Q(1, 15)).exp_pi_i() * integral


def widths(term, degree, work):
    """Compute both modulus sizes without building pre-scaled moment vectors."""
    pi = Q(pi_fixed(work), 1 << work)
    scaled = (tuple(tuple(pi*x for x in row) for row in form)
              for form in (term.real, term.imag))
    return (_Cube(*scaled, degree).bits,
            _Cube(term.real, term.imag, degree).bits)


def audit(*, stream=True):
    params, term = sample()
    degree = proof_degree(term, params.lam)
    work, output = 256*params.lam, 128*params.lam
    before, after = widths(term, degree, work)
    print("length 257 b 14 lambda", params.lam, "degree", degree,
          "working bits", work, "output bits", output)
    print("modulus bits with pi inside", before, "with pi deferred", after, flush=True)
    x, y = contribution(term, degree, work, output, stream=stream)
    with ctx.workprec(output+256):
        ref = independent()
        err = ref*(1 << output)-acb(x, y)
        if not (abs(err.real) < Q(1, 2) and abs(err.imag) < Q(1, 2)):
            raise ArithmeticError(("component rounding failed", err))
        print("reference", ref.str(32))
        print("errors in last-place units", abs(err.real).upper().str(10),
              abs(err.imag).upper().str(10))
    print("SHA-256 of the two signed decimal numerators, one per line",
          sha256(f"{x}\n{y}\n".encode("ascii")).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors", action="store_true",
                        help="keep every face vector for comparison (about 4 GiB peak RSS)")
    audit(stream=not parser.parse_args().vectors)
