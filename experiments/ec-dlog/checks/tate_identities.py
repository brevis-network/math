"""Exact identities at a split node.  Run with sage -python.

No input is read.  The two sides of the integral check are computed by
different methods, using integer polynomial reduction and formal Tate series.
"""

from math import prod
from itertools import product
from sage.all import (ZZ, GF, EllipticCurve, PolynomialRing, LaurentPolynomialRing,
                      PowerSeriesRing, prime_range, divisors, crt)


def sign(j):
    return 1 if j % 2 == 0 else -1


def triangular(j):
    return (j * (j - 1)) // 2


def theta(z, t, order):
    """A symmetric window retaining every term of t-degree <= order."""
    return sum(sign(j) * t**triangular(j) * z**j
               for j in range(-order, order + 2) if triangular(j) <= order)


def lambert_boxes(z, b, t, order):
    """The four rectangular sums, skipping only terms of vanishing t-degree."""
    out = t.parent().zero()
    for bit in (0, 1):
        for left, right in product(range(order + 1), repeat=2):
            j = left + right + bit
            if triangular(j + 1) <= order:
                out += sign(j) * t**triangular(j + 1) * sum(
                    z**(b * (left - right) + i) for i in range(b))
    nonzero = t.parent().zero()
    for a in range(1, order + 1):
        for k in range(order + 1):
            power = triangular(a + 1) + a * k
            if power <= order:
                nonzero += sign(a) * t**power * (z**k - z**(-k - 1))
    return out + theta(z**b, t, order) * nonzero


def lambda_series(t, order):
    # The same unit computed from the derivative and the product.
    u = sum(sign(j) * (2 * j + 1) * t**triangular(j + 1)
            for j in range(order + 1) if triangular(j + 1) <= order)
    v = prod((1 - t**j)**3 for j in range(1, order + 1))
    assert (u - v).valuation() > order
    return u


def check_laurent():
    order = 18
    A = LaurentPolynomialRing(ZZ, 'Z')
    z = A.gen()
    R = PowerSeriesRing(A, 't', default_prec=order + 1)
    t = R.gen().add_bigoh(order + 1)
    unit = lambda_series(t, order)
    for b in (1, 2, 3, 5, 9):
        boxes = lambert_boxes(z, b, t, order)
        d = theta(z, t, order) * boxes - unit * theta(z**b, t, order)
        assert d.prec() > order and d.valuation() > order
        assert all(boxes[i](1) == b * unit[i] for i in range(order + 1))
    print("Lambert: 5 Laurent-polynomial identities through degree 18, including Z = 1")


def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1**2 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
    delta = -(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, delta


def family(s, extension=False):
    if not extension:
        # E(1) is y^2 - y = x^3 - x with two integral points (0,1),(1,1).
        return ((1 - s, 0 * s, -s, -s, s * (1 - s)),
                (2 * (1 - s), 6 - 5 * s), (1, 1))
    # E(alpha) is y^2+y = x^3 + alpha*x + 1, alpha^3+alpha+1=0.
    # Both coordinates of each of the two points are specialized only after
    # reducing the polynomial to the multilinear y-basis.
    h = s**3 + s
    return ((1+h, 0*s, h, s, h), (2+h, 6+s), (s**2, s))


def integral_reference(extension):
    # Compute [delta^10 psi_3(P+Q) W_(2,1) W_(2,0)] in the free
    # Y1,Y2 basis, then apply the multilinear functional.
    R = PolynomialRing(ZZ, ('s', 'y', 'w'))
    s, y, w = R.gens()
    a, (x1, x2), _ = family(s, extension)
    a1, a2, a3, a4, a6 = a
    b2, b4, b6, b8, *_ = invariants(a)
    difference = x2 - x1
    X = (w - y)**2 + a1 * (w - y) * difference - (a2 + x1 + x2) * difference**2
    F = (3 * X**4 + b2 * X**3 * difference**2 + 3 * b4 * X**2 * difference**4
         + 3 * b6 * X * difference**6 + b8 * difference**8)
    F *= (x1 * difference**2 - X) * (2 * y + a1 * x1 + a3)
    for v, x in ((y, x1), (w, x2)):
        L, M = a1 * x + a3, x**3 + a2 * x**2 + a4 * x + a6
        while F.degree(v) >= 2:
            deg = F.degree(v)
            head = F.coefficient({v: deg})
            F -= head * v**(deg - 2) * (v**2 + L * v - M)
    assert F.degree(y) <= 1 and F.degree(w) <= 1
    r = PolynomialRing(ZZ, 'u')
    ys = family(r.gen(), extension)[2]
    result = r(F(r.gen(), *ys))
    if not extension:
        assert result(1) == -7
    return result


def same(u, v, order):
    d = u - v
    assert d.prec() > order and d.valuation() > order, (order, d)


def series_root(f, k, order):
    # Only roots with constant term one are requested.
    assert f[0] == 1
    y = f.parent()(1)
    depth = 1
    while depth <= order:
        y = (y + (f - y**k) / (k * y**(k - 1))).add_bigoh(order + 1)
        depth *= 2
    same(y**k, f, order)
    return y


def x_and_derivative(u, t, order):
    # z = U dX/dU = 2Y + X
    x, z = u / (1 - u)**2, u * (1 + u) / (1 - u)**3
    inv = 1 / u
    for j in range(1, order + 1):
        power = t**j
        for k in divisors(j):
            x += power * k * (u**k + inv**k - 2)
            z += power * k**2 * (u**k - inv**k)
    return x, z


def tate_family(ell, order, extension):
    base = GF(ell)
    R = PowerSeriesRing(base, 's', default_prec=order + 1)
    s = R.gen().add_bigoh(order + 1)
    a, xs, ys = family(s, extension)
    b2, _, _, _, c4, c6, delta = invariants(a)
    sums = {k: sum(j**k * s**j / (1 - s**j) for j in range(1, order + 1))
            for k in (3, 5)}
    aT = (R(1), R(0), R(0), -5 * sums[3], -(5 * sums[3] + 7 * sums[5]) / 12)
    _, _, _, _, c4t, c6t, dt = invariants(aT)
    r = dt / c4t**3
    t = r.reverse()(delta / c4**3)
    assert t[1] == -1
    scale = series_root(c4 / c4t(t), 4, order)
    same(c6, scale**6 * c6t(t), order)
    lam = lambda_series(t, order)
    a1, a2, a3, a4, a6 = a
    branches = []
    for xi, prime in zip(xs, (2, 3)):
        target = (xi + b2 / 12) / scale**2 - R(1) / 12
        u = R(prime - 1) / prime
        depth = 1
        while depth <= order:
            x, z = x_and_derivative(u, t, order)
            u = (u + (target - x) * u / z).add_bigoh(order + 1)
            depth *= 2
        x, z = x_and_derivative(u, t, order)
        same(target, x, order)
        y = (scale**3 * z - a1 * xi - a3) / 2
        same(y**2 + (a1 * xi + a3) * y, xi**3 + a2 * xi**2 + a4 * xi + a6, order)
        assert y[0] == prime * (prime - 1)**2
        branches.append(((u, y), (1 / u, -y - a1 * xi - a3)))
    return t, scale, lam, a, xs, ys, branches


def net_at_node(v, us, t, scale, lam, order, b=None):
    a, c = v
    u, w = us
    alpha, beta, pair = a*a - a*c, c*c - a*c, a*c
    wt = alpha + beta + pair
    z = u**a * w**c
    denominator = (theta(u, t, order)**alpha * theta(w, t, order)**beta *
                   theta(u*w, t, order)**pair)
    if b is None:
        return ((scale*lam)**(wt-1) * u**triangular(a) * w**triangular(c)
                * theta(z, t, order) / denominator)
    return ((scale*lam)**((b*b-1)*wt)
            * u**(triangular(b*a) - triangular(a))
            * w**(triangular(b*c) - triangular(c))
            * denominator**(1-b*b) * lambert_boxes(z, b, t, order) / lam)


def check_branch(ell, order, extension):
    t, scale, lam, a, xs, ys, branches = tate_family(ell, order, extension)
    x1, x2 = xs
    a1, a2, a3, _, _ = a
    b2, b4, b6, b8, *_ = invariants(a)
    result = t.parent().zero()
    for i, j in product((0, 1), repeat=2):
        u, y = branches[0][i]
        w, h = branches[1][j]
        y_alt, h_alt = branches[0][1-i][1], branches[1][1-j][1]

        def net(v, b=None):
            return net_at_node(v, (u, w), t, scale, lam, order, b)

        slope = (h-y) / (x2-x1)
        xsum = slope**2 + a1*slope - a2 - x1 - x2
        same(net((1, -1)), x2-x1, order)
        same(net((2, 1)), x1-xsum, order)
        same(net((2, 0)), 2*y + a1*x1 + a3, order)
        same(net((0, 0), 3), 3, order)
        same(net((1, 1), 3), 3*xsum**4 + b2*xsum**3 + 3*b4*xsum**2
             + 3*b6*xsum + b8, order)
        # A fresh identity involving negative components and an odd quotient.
        v = (2, -1)
        W = net(v)
        X = x1 * W**2 - net((3, -1)) * net((1, -1))
        same(net(v, 3), 3*X**4 + b2*X**3*W**2 + 3*b4*X**2*W**4
             + 3*b6*X*W**6 + b8*W**8, order)
        val = (x2-x1)**10 * net((1, 1), 3) * net((2, 1)) * net((2, 0))
        result += val * (ys[0]-y_alt)/(y-y_alt) * (ys[1]-h_alt)/(h-h_alt)
    assert result.prec() > order
    return result


def check_family(extension):
    integral = integral_reference(extension)
    order = 70 if extension else 26
    assert integral.degree() <= (66 if extension else 22) < order
    primes, values = [], []
    bound = sum(abs(c) for c in integral.list())
    for ell in prime_range(1009, 1200):
        result = check_branch(ell, order, extension)
        assert all(result[i] == integral[i] for i in range(order + 1))
        primes.append(ell)
        values.append([ZZ(result[i]) for i in range(order + 1)])
        if prod(primes) > 8 * bound and len(primes) >= 6:
            break
    modulus = prod(primes)
    assert modulus > 8 * bound
    restored = []
    for j in range(order+1):
        c = crt([value[j] for value in values], primes)
        restored.append(c if 2*c < modulus else c-modulus)
    assert integral.parent()(restored) == integral
    if extension:
        field = GF(8, name="a", modulus=[1, 1, 0, 1])
        a = field.gen()
        curve = EllipticCurve(field, [0, 0, 1, a, 1])
        P, Q = curve(1, a**2), curve(a, a)
        R = P+Q
        expected = ((Q[0]-P[0])**10 * curve.division_polynomial(3)(R[0])
                    * (P[0]-R[0]) * (2*P[1]+1))
        recovered = sum(field(c) * a**j for j,c in enumerate(restored))
        assert expected == recovered == a+1
    else:
        recovered = sum(restored)
        assert recovered == -7
    print("Tate: %s primes x 4 branches x 6 identities through degree %s" %
          (len(primes), order))
    print("Multilinear evaluation: integral polynomial degree %s, norm %s, final value %s" %
          (integral.degree(), bound, recovered))


def main():
    check_laurent()
    check_family(False)
    check_family(True)


if __name__ == '__main__':
    main()
