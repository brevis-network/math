"""A fixed scalar identity, with enclosures at every analytic reduction.

Run with sage -python checks/certified_scalar.py. This is a small check of the
mathematics in Sections 5, A and C. It reads no arguments or outside data.
It does not perform an elliptic-curve group operation.
"""

from collections import Counter
from functools import lru_cache

from sage.all import ComplexBallField, QQ, RealBallField


# The test is over squares <= 5, with a length-32 radial Fourier projection.
R = RealBallField(160)
C = ComplexBallField(160)
PI = R.pi()
COUNTS = Counter()
RADIUS = 6


def enclose(z, error):
    return C(z.real().add_error(error), z.imag().add_error(error))


@lru_cache(maxsize=8192)
def weight(r):
    return (-PI*R(r)).exp()


@lru_cache(maxsize=8192)
def phase(r):
    return C(0, 2*PI*R(r)).exp()


def character(r):
    return phase(r - r.floor())


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def add(x, y, n):
    return (x[0]+n*y[0], x[1]+n*y[1])


def gram_basis(B, D):
    """Exact two-dimensional Gauss reduction in metric diag(B,1/B)."""
    def ip(x, y):
        return B*x[0]*y[0]+x[1]*y[1]/B

    z, u = QQ(0), QQ(1)
    v, w = (u, -D), (z, u)
    for _ in range(32):
        m = (ip(v, w)/ip(v, v)+QQ(1)/2).floor()
        w = add(w, v, -m)
        if ip(v, v) <= ip(w, w):
            break
        v, w = w, v
    else:
        raise RuntimeError("Unexpected Gauss reduction length on the fixed grid")
    assert abs(det(v, w)) == 1
    assert 2*abs(ip(v, w)) <= ip(v, v) <= ip(w, w)
    return ip, v, w


def poisson(B, D, a, b, f, g, c):
    """First sum in the second variable, then along the short prefix."""
    ip, v, w = gram_basis(B, D)
    h = -a, -g
    G = ip(v, v)
    dual = G < 1
    COUNTS["dual prefix" if dual else "empty prefix"] += 1
    amplitude = (R(B) * R(G if dual else 1)).sqrt()**(-1)
    assert amplitude <= 201

    def freq(y):
        return f*y[0]-b*y[1]

    # The squared orthogonal lengths are 1/G and G (empty prefix) or
    # 1/G and 1/G (rank-one prefix). On this grid each length is >= 3/4.
    assert 16/G >= 9 and (dual or 16*G >= 9)
    n0 = (-det(v, h)/det(v, w)).floor()
    total = C.zero()
    for n in range(n0-8, n0+9):
        t = add(h, w, n)
        s = ip(v, t)/G
        t_perp = add(t, v, -s)
        dist = ip(t_perp, t_perp)
        if dist > RADIUS**2:
            continue
        j0 = (freq(v) if dual else -s).floor()
        for j in range(j0-8, j0+9):
            if dual:
                sq = dist + (j-freq(v))**2/G
                arg = freq(t_perp) + j*s
            else:
                x = add(t, v, j)
                sq, arg = ip(x, x), freq(x)
            if sq <= RADIUS**2:
                total += weight(sq)*character(arg)
                COUNTS["retained lattice points"] += 1
    # The omitted Gaussian mass is <= exp(-pi*6^2/2) * (1+sqrt(2)/(3/4))^2.
    tail = 9*weight(QQ(18))
    return amplitude*character(c+f*a)*enclose(total, tail)


def direct(A, a, q):
    """Independent one-dimensional enclosure, also used at the bottom."""
    alpha, beta, gamma = q
    total = C.zero()
    assert A >= QQ(1)/6
    j0 = a.floor()
    for j in range(j0-16, j0+17):
        sq = A*(j-a)**2
        if sq <= RADIUS**2:
            total += weight(sq)*character(alpha*j*j + beta*j + gamma)
    # 1 + sqrt(2/A) < 5 on this grid.
    return enclose(total, 5*weight(QQ(18)))


def theta(A, a, q):
    """The selected child is the only recursive call. All other data are Gram entries."""
    COUNTS["visited levels"] += 1
    if A >= 1:
        return direct(A, a, q)
    alpha, beta, gamma = q
    centers = [(a-i)/2 for i in (0, 1)]
    linear = [4*alpha*i+2*beta for i in (0, 1)]
    constant = [alpha*i*i+beta*i+gamma for i in (0, 1)]

    def gram(i, j):
        return sum(poisson(2*A, 4*alpha, centers[i]+centers[j], centers[i]-centers[j],
                           (linear[i]-linear[j]+rho)/2, (linear[i]+linear[j]-rho)/2,
                           constant[i]-constant[j]) for rho in (0, 1))/2

    diag = [gram(i, i) for i in (0, 1)]
    assert all(0 in value.imag() for value in diag)
    if all(value.real() < QQ(1)/2**62 for value in diag):
        # Both children have modulus below 2^-31. No phase pivot is needed.
        COUNTS["small diagonal"] += 1
        return enclose(C.zero(), QQ(1)/2**30)
    pivot = max((0, 1), key=lambda i: diag[i].real().mid())
    assert diag[pivot].real() > 0
    COUNTS[f"pivot {pivot}"] += 1
    child = theta(4*A, centers[pivot], (4*alpha, linear[pivot], constant[pivot]))
    assert 0 not in child
    result = (diag[pivot]+gram(1-pivot, pivot))/child.conjugate()
    reference = direct(A, a, q)
    assert result.overlaps(reference)
    assert result.real().rad() < 2.0**-50 and result.imag().rad() < 2.0**-50
    return result


def main():
    # ell=7, g=3, P(x)=binomial(x,2)-2x+2. This is an integer, including
    # at every negative input. No division by 2 modulo 6 is involved.
    period, length = 6, 32
    f = [pow(3, j, 7) for j in range(period)]
    assert sorted(f) == list(range(1, 7))
    exact = sum(f[(x*(x-1)//2-2*x+2) % period] for x in range(-2, 3))
    total = C.zero()
    for h in range(period):
        neg = sum(f[j]*character(-QQ(j*h)/period) for j in range(period))
        for k in range(length):
            radial = sum(weight(-QQ(j)/6)*character(-QQ(j*k)/length) for j in range(6))
            q = QQ(h)/12+QQ(k)/length, -QQ(5*h)/12, QQ(h)/3
            total += neg*radial*theta(QQ(1)/6, QQ(0), q)
    total /= period*length

    # For a false residue-class match x^2>=32, its multiplier after
    # inversion is at most 6 exp(5 pi/6) exp(-pi*x^2/6). Keep half of
    # the Gaussian for summability before bounding the other half.
    alias = 6*weight(-QQ(5)/6)*weight(QQ(32)/12)*(1+R(12).sqrt())
    assert alias < QQ(1)/8
    certified = enclose(total, alias)
    assert certified.real().rad() < QQ(1)/4 and exact in certified.real()
    assert 0 in certified.imag() and certified.real().mid().round() == exact
    assert all(COUNTS[key] for key in ("empty prefix", "dual prefix"))
    assert COUNTS["visited levels"] == 3*period*length
    print("Analytic checks", dict(sorted(COUNTS.items())))
    print("Before alias bound", total)
    print("After alias bound", certified)
    print(f"PASS: certified integer {exact}, residue mod 7 = {exact % 7}")
    # Outside the main grid, a broad Gaussian centred at zero and
    # frequency 1/4 gives a near-zero value in both parity classes.
    almost = theta(QQ(1)/400, QQ(0), (QQ(0), QQ(1)/4, QQ(0)))
    independent = sum(weight(QQ(i*i)/400)*character(QQ(i)/4)
                      for i in range(-160, 161))
    independent = enclose(independent, 30*weight(QQ(32)))
    assert COUNTS["small diagonal"] == 1
    assert independent.overlaps(almost)
    assert abs(independent) < QQ(1)/2**100
    print("PASS: small-diagonal return checked by an independent enclosure")


if __name__ == "__main__":
    main()
