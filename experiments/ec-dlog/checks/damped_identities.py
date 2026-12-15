"""Fixed checks of the damped cone formulas in paper/balls.tex.

Run with python3 and mpmath. These test finite identities, including the
signs of individual Fourier frequencies. There is no curve or group input.
"""

from itertools import product
from math import comb

import mpmath as mp


def phase(x):
    return mp.expjpi(2 * x)


def centered_cdf(x):
    return mp.erf(mp.sqrt(mp.pi) * x) / 2


def cone(nu, k):
    return int(nu >= 0) - int(k < 0)


def triangular(l):
    return l * (l - 1) // 2


def window(u, v):
    return mp.exp(-2 * mp.pi * u * v) * (
        centered_cdf(u - v) - centered_cdf(u / 2 - 2 * v)
    )


def scaled_pair(nu, k, scale, D):
    return (nu + mp.mpf("0.5")) * scale / D, (k + mp.mpf("0.5")) / (D * scale)


def check_stretch():
    """Both axes, both signs and the two off-cone quadrants."""
    K, b, h, N = 9, 3, 1, 3
    J = (h + 1) ** 2 * K
    D = mp.sqrt(J)
    # P=8: [2^(r-1),2^r] intersects [1/192,192] exactly for -7 <= r <= 8.
    scales = [mp.mpf(2) ** r for r in range(-7, 9)]
    max_err = max_variation = joint_err = mp.mpf(0)
    for nu, k in product(range(-5, 6), repeat=2):
        ws = [window(*scaled_pair(nu, k, t, D)) for t in scales]
        variation = mp.fsum(abs(w) for w in ws)
        max_variation = max(max_variation, variation)
        shifted = mp.fsum(ws) * mp.exp(mp.pi * (nu + k + mp.mpf("0.5")) / J)
        direct = cone(nu, k) * mp.exp(-2 * mp.pi * nu * k / J)
        max_err = max(max_err, abs(shifted - direct))

        # Reinsert the other Gaussian terms and a nonconstant quadratic phase.
        l = (nu - 2 * k) % 5 - 2
        w = b * l + k
        E0 = triangular(l) + triangular(nu + 1)
        E = E0 + nu * k
        R = K * (triangular(l) + nu**2) + w**2
        U = mp.mpf(1) / (N + 1) + mp.mpf(R) / (32 * (h + 1) * K**2)
        G = U / 32 + (2 * E0 - nu - k - mp.mpf("0.5")) / J
        base = mp.mpf(3 * w + 5 * E) / 13
        lhs = cone(nu, k) * (-1)**(l + nu) * phase(base)
        lhs *= mp.exp(-mp.pi * (U / 32 + mp.mpf(2 * E) / J))
        rhs = mp.exp(-mp.pi * G) * mp.fsum(ws) * phase(base + mp.mpf(l + nu) / 2)
        joint_err = max(joint_err, abs(lhs - rhs))

    assert max_variation <= 1 + mp.mpf("1e-92")
    assert max(max_err, joint_err) < mp.mpf("1e-90")
    print("Half shifts: 121 pairs, maximum error", mp.nstr(max_err, 6),
          "with Gaussian and phase", mp.nstr(joint_err, 6),
          "maximum absolute sum", mp.nstr(max_variation, 12))

    err = mp.mpf(0)
    for nu, k in ((2, 3), (2, -3), (-1, 1), (-2, -3), (-1, 0)):
        u, v = scaled_pair(nu, k, 1, D)
        val = mp.quad(
            lambda s: (s*u + v/s) * mp.exp(-mp.pi * ((s*u)**2 + (v/s)**2)) / s,
            [mp.mpf("0.5"), 1],
        )
        err = max(err, abs(val - window(u, v)))
    assert err < mp.mpf("1e-90")
    print("Stretch integral: 5 identities, maximum error", mp.nstr(err, 6))


def check_radial():
    # Small period for the identity only, not the production accuracy bound.
    K, h, m = 4, 2, 2
    J = (h + 1)**2 * K
    L = J * (m + 1)
    roots = [phase(mp.mpf(j) / L) for j in range(L)]
    weights = []
    for r in range(L):
        ratio = mp.exp(2 * mp.pi / J) * roots[-r]
        geometric = (1 - ratio**(K+1)) / ((1 - ratio) * L)
        explicit = mp.fsum(mp.exp(2 * mp.pi * j / J) * roots[-r*j % L]
                           for j in range(K+1)) / L
        assert abs(geometric - explicit) < mp.mpf("1e-93")
        weights.append(geometric)

    degrees = [0, 1, 2, 3, 4, 5, 6, 106, 107, 108, 109, 110, 111, 112, 113, 218]
    err = mp.mpf(0)
    for E in degrees:
        got = mp.exp(-2 * mp.pi * E / J) * mp.fsum(
            weight * roots[r*E % L] for r, weight in enumerate(weights))
        q, j = divmod(E, L)
        target = mp.exp(-2 * mp.pi * q * (m + 1)) if j <= K else 0
        err = max(err, abs(got - target))
    assert err < mp.mpf("1e-90")
    print("Radial Fourier: 16 degrees including aliases, maximum error", mp.nstr(err, 6))


def check_reflection():
    """A weighted reflection must cancel even at nonzero even frequencies."""
    ell, generator = 13, 2
    period = ell - 1
    powers = [pow(generator, j, ell) for j in range(period)]
    assert len(set(powers)) == period
    roots = [phase(mp.mpf(j) / period) for j in range(period)]
    b, K, N, h = 3, 9, 3, 1
    checked = failures = 0
    for l, k in ((-1, 116), (0, 108), (-2, 131)):
        # nu=0 and ||x||^2=1. Both reflected terms lie beyond U=2.
        other_l, other_k = 1 - l, k + b * (2 * l - 1)
        assert k >= 0 and other_k >= 0
        assert 1 - other_l == l and other_k + b * (2 * other_l - 1) == k
        data = []
        for degree_index, geom_index in ((l, k), (other_l, other_k)):
            w = b * degree_index + geom_index
            E = triangular(degree_index)
            R = K * E + w*w
            U = mp.mpf(1) / (N+1) + mp.mpf(R) / (32 * (h+1) * K**2)
            assert 0 <= E <= K and U > 2
            # A common real weight in the transition range of the flat top.
            weight = 1 - (1 - mp.exp(-mp.pi * U / 32))**2
            P = (3 * w + 5 * E) % period
            data.append((P, degree_index & 1, weight))
        (p0, bit0, weight0), (p1, bit1, weight1) = data
        assert p0 == p1 and bit0 != bit1 and weight0 == weight1
        assert 0 < weight0 < 1
        assert powers[p0] + powers[(p0 + period//2) % period] == ell

        for frequency in range(1, period):
            signed = mp.fsum(weight * roots[(frequency*P + bit*period//2) % period]
                             for P, bit, weight in data)
            assert abs(signed) < mp.mpf("1e-95")
            checked += 1
            # Negative control: putting the sign in the base multiplies
            # the parity phase by frequency instead of applying it once.
            wrong = mp.fsum(weight * roots[(frequency*(P + bit*period//2)) % period]
                            for P, bit, weight in data)
            if frequency % 2 == 0:
                assert abs(abs(wrong) - 2 * weight0) < mp.mpf("1e-95")
                failures += 1
            else:
                assert abs(wrong) < mp.mpf("1e-95")
    assert (checked, failures) == (33, 15)
    print("Reflection: 33 nonzero frequencies, 15 even-frequency negative controls")


def check_paired():
    """Compare the eight complex terms of a damped pair to two CDF differences."""
    D = mp.mpf(6)
    assert window(mp.mpf(1), mp.mpf(0)) > mp.mpf(1)/64
    err = mp.mpf(0)
    for left, right in (((0, 1, 1), (-1, -2, 2)),
                        ((-1, 1, mp.mpf("0.5")), (1, -1, 1)),
                        ((2, 0, 1), (1, -2, 2))):
        u, v = scaled_pair(*left, D)
        w, z = scaled_pair(*right, D)
        radius = u*u + v*v + w*w + z*z
        exact = mp.exp(-4 * mp.pi * radius) * window(u, v) * window(w, z)

        def integrand(t):
            A, B = 2*t / (1+t*t), (1-t*t) / (1+t*t)
            a, b = u-v, u/2-2*v
            c, d = w-z, w/2-2*z
            if t == 0:
                return 2 * (a-b) * (c-d)
            return mp.fsum(
                sign1 * sign2 * sign / (4j * mp.pi * t)
                * mp.exp(-mp.pi * A*A * (x*x + y*y)) * phase(sign * A * B * x * y)
                for x, sign1 in ((a, 1), (b, -1))
                for y, sign2 in ((c, 1), (d, -1))
                for sign in (-1, 1)
            )

        value = mp.exp(-mp.pi * (4 * radius + 2*u*v + 2*w*z))
        value *= mp.quad(integrand, [0, mp.mpf("0.5"), 1])
        err = max(err, abs(value - exact))
    assert err < mp.mpf("1e-90")
    print("Damped Plackett: 3 eight-term integrals, maximum error", mp.nstr(err, 6))


def check_extrapolation():
    # At epsilon_j=4+j/(64*l), constant and positive-degree moments must
    # reproduce the values at zero. Clear powers of 64*l before summation.
    for l in (2, 8, 16):
        weights = [(-1)**j * comb(256*l+j-1, j) * comb(257*l, l-j)
                   for j in range(l+1)]
        for i in range(l+1):
            assert sum(w * (256*l+j)**i for j, w in enumerate(weights)) == int(i == 0)
        assert sum(map(abs, weights)) < 2**(11*l)
    print("Extrapolation: exact integer weights at orders 2, 8 and 16")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the numerical assertions are active")
    with mp.workdps(100):
        check_stretch()
        check_radial()
        check_reflection()
        check_paired()
        check_extrapolation()
