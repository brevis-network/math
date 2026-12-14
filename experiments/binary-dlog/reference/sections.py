"""Projective jets of the two pencils and the resulting circles (§4).

Order-three Taylor expansions also handle wild ramification
multiplicity and sections supported at a single point. All coefficients
are ordinary power-series coefficients (no divisions by factorials).
"""

from collections import Counter
from functools import lru_cache

from .curves import O
from .kernel import kernel_line


def times(k, x, y, length=4):
    z = [0]*length
    for i, a in enumerate(x[:length]):
        if a:
            for j, b in enumerate(y[:length-i]):
                if b:
                    z[i+j] ^= k.mul(a, b)
    return z


def inverse_times(k, top, bottom):
    """Divide a series by a series with constant term 1, truncating."""
    if bottom[0] != 1:
        raise ValueError("denominator must have constant term one")
    y = list(top)
    for i in range(len(y)):
        for j in range(1, min(i+1, len(bottom))):
            y[i] ^= k.mul(bottom[j], y[i-j])
    return y


def pencil_jet(curve, W, base):
    """Projective value of F(W+Z) through order 3 in t=x(Z)/y(Z).

    If base=O the pencil is the x coordinate. Otherwise it is the slope
    through base. Cancel exactly one common t at the base point.
    """
    k, A, B = curve.field, curve.A, curve.B
    f = k.mul
    # v=1/x(Z)=t^2/(1+t+A*t^2+B*t^2*v^2). The omitted term first
    # contributes to the coefficient of t^8 in v.
    v = inverse_times(k, [0, 0, 1, 0, 0, 0, 0], [1, 1, A])
    one = [1, 0, 0, 0]
    if W is O:
        if base is O:
            return one, v[:4]
        r, s = base
        # Projective slope [1+s*t*v : t*(1+r*v)].
        return [1, 0, 0, s], [0, 1, 0, r]
    x, y = W
    # Slope between W and Z is t^-1+p, with
    # p = (y+x/t)*v/(1+x*v). Compute p and delta through order five.
    top = [f(y, v[i]) ^ f(x, v[i+1]) for i in range(6)]
    bottom = [1] + [f(x, a) for a in v[1:]]
    p = inverse_times(k, top, bottom)
    delta = p.copy()
    for i in range(3):
        delta[2*i] ^= k.square(p[i]) ^ f(B, k.square(v[i]))
    X = delta[:5]
    X[0] ^= x
    if base is O:
        return X[:4], one
    Y = times(k, p, delta, 5)
    for i in range(5):
        Y[i] ^= X[i] ^ delta[i+1]
    Y[0] ^= y
    X[0] ^= base[0]
    Y[0] ^= base[1]
    shift = int(W == base)
    if not (X[shift] or Y[shift]):
        raise ArithmeticError("common zero remains in projective coordinates")
    return Y[shift:shift+4], X[shift:shift+4]


def projective_value(k, jet):
    a, b = jet[0][0], jet[1][0]
    if not (a or b):
        raise ArithmeticError("undefined projective point")
    return None if b == 0 else k.div(a, b)


def segre_jet(k, first, second):
    """Rows of the four products, indexed by power-series degree."""
    return tuple(zip(*(times(k, a, b) for a in first for b in second)))


def plane(k2, divisor, jets):
    """Unique Hermitian representative up to scaling by k^x."""
    rows = [row for t, m in Counter(divisor).items() for row in jets[t][:m]]
    a = kernel_line(k2, rows, 4)
    b = [k2.bar(a[i]) for i in (0, 2, 1, 3)]
    if a != b:
        a = [x ^ y for x, y in zip(a, b)]
    e, t, tbar, f = a
    if not (e < k2.q and f < k2.q and tbar == k2.bar(t)):
        raise ArithmeticError("plane is not fixed by the twisted involution")
    return e, t, f


@lru_cache(maxsize=8)
def norm_one(k2):
    return tuple(a for a in range(1, k2.order) if k2.norm(a) == 1)


def roots(k2, form):
    """Roots of e*N(x)+Tr(t*x)+f on P^1(k2), counting multiplicity."""
    e, t, f = form
    k, q = k2.base, k2.q
    if e:
        t = k2.div(t, e)
        f = k.div(f, e)
        center = k2.bar(t)
        radius_squared = f ^ k2.norm(t)
        if radius_squared:
            r = k.sqrt(radius_squared)
            for z in norm_one(k2):
                yield center ^ k2.mul(r, z), 1
        else:
            yield center, q+1
    elif t:
        yield None, 1
        z = k2.mul(f, k2.w)
        inv = k2.inv(t)
        for a in range(q):
            yield k2.mul(z ^ a, inv), 1
    elif f:
        yield None, q+1
    else:
        raise ArithmeticError("zero section")


def pencil_value(curve, W, base):
    """A projective pair for the pencil, using the tangent at its base."""
    if base is O:
        return (1, 0) if W is O else (W[0], 1)
    if W is O:
        return 1, 0
    if W == base:
        # dy/dx=(x^2+y)/x, including the vertical tangent when x=0.
        return curve.field.square(W[0]) ^ W[1], W[0]
    return W[1] ^ base[1], W[0] ^ base[0]


def segre_value(k, first, second):
    return tuple(k.mul(x, y) for x in first for y in second)


def three_points(k2, divisor, values):
    """Use three distinct points on a complete quartic to obtain its plane."""
    distinct = list(dict.fromkeys(divisor))
    if len(distinct) < 3:
        raise ValueError("three distinct points required")
    # The fourth point, with its multiplicity, is forced by the point sum.
    triples = {t: [values[t]] for t in distinct}
    return plane(k2, distinct[:3], triples)

