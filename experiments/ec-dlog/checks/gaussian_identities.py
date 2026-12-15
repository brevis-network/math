"""Fixed numerical checks for equations (4)–(8) of notes/quadratic.md.

Run with Python 3 and mpmath. No files or arguments are required.
These small examples check signs and normalizations, not asymptotic costs.
"""

from itertools import product

from mpmath import mp


def phase(t):
    """The convention in the note is e(t) = exp(+2 pi i t)."""
    return mp.expjpi(2 * t)


def gaussian(x, s, a):
    return mp.exp(-mp.pi * ((x - a) / s) ** 2)


def samples(s, a):
    """Use eight Gaussian widths on each side, including shifted centers."""
    lo = int(mp.ceil(a - 8 * s))
    hi = int(mp.floor(a + 8 * s))
    return [(x, gaussian(x, s, a)) for x in range(lo, hi + 1)]


def check_intervals(compare):
    a = -mp.mpf(1) / 2
    b = mp.mpf(7) / 2
    s = mp.mpf(5) / 7

    def smoothed(x, width):
        scale = mp.sqrt(mp.pi) / width
        return (mp.erf(scale * (x - a)) - mp.erf(scale * (x - b))) / 2

    for x in (-1, 1, 4):
        coarse = mp.quad(lambda t: gaussian(x, b - a, a + (b - a) * t), [0, 1])
        compare("interval average (4)", coarse, smoothed(x, b - a))

        def derivative(t, c):
            return (x - c) * gaussian(x, s * t, c) / (s * t**2)

        fine = mp.quad(lambda t: derivative(t, a) - derivative(t, b), [1, 2])
        compare("scale difference (4)", fine, smoothed(x, s) - smoothed(x, 2 * s))
        t = mp.mpf(13) / 8
        h = mp.ldexp(mp.mpf(1), -160)
        for c in (a, b):
            diff = (gaussian(x, s * t, c + s * h) - gaussian(x, s * t, c))
            compare("center derivative", diff / (2 * mp.pi * h), derivative(t, c))


def check_gram(compare):
    """Both off-diagonal orders are checked as complex numbers."""
    s, a = mp.mpf(9) / 4, mp.mpf(2) / 5
    alpha, beta, gamma = mp.mpf(3) / 11, -mp.mpf(7) / 13, mp.mpf(2) / 17

    def q(x):
        return alpha * x**2 + beta * x + gamma

    direct = mp.fsum(weight * phase(q(z)) for z, weight in samples(s, a))
    centers = [(a - i) / 2 for i in (0, 1)]
    children = [
        mp.fsum(weight * phase(q(2 * x + i)) for x, weight in samples(s / 2, centers[i]))
        for i in (0, 1)
    ]
    compare("parity split (5)", direct, sum(children))
    linear = [4 * alpha * i + 2 * beta for i in (0, 1)]
    width = s / mp.sqrt(2)
    gram = {}
    for i, j in product((0, 1), repeat=2):
        us = samples(width, centers[i] + centers[j])
        vs = samples(width, centers[i] - centers[j])
        f = (linear[i] - linear[j]) / 2
        g = (linear[i] + linear[j]) / 2
        c = q(i) - q(j)
        # Compute both parity characters separately. Do not filter on u == v mod 2.
        terms = []
        for rho in (0, 1):
            values = (
                gu * gv * phase(4 * alpha * u * v + f * u + g * v + c
                                + mp.mpf(rho * (u - v)) / 2)
                for u, gu in us for v, gv in vs
            )
            terms.append(mp.fsum(values))
        gram[i, j] = sum(terms) / 2
        compare("Gram and parity characters", gram[i, j], children[i] * mp.conj(children[j]))

    pivot = max((0, 1), key=lambda j: gram[j, j].real)
    recovered = sum(gram[i, pivot] for i in (0, 1)) / mp.conj(children[pivot])
    compare("Gram column reconstruction", recovered, direct)


def check_poisson(compare):
    """Two unequal widths and a nonsymmetric matrix expose transpose errors."""
    r = (mp.mpf(5) / 7, mp.mpf(11) / 12)
    a = (mp.mpf(2) / 7, -mp.mpf(5) / 8)
    b = (mp.mpf(3) / 11, mp.mpf(5) / 13)
    f = (mp.mpf(1) / 5, -mp.mpf(2) / 11)
    g = (-mp.mpf(3) / 17, mp.mpf(5) / 19)
    c = -mp.mpf(7) / 23
    matrix = ((mp.mpf(1) / 3, mp.mpf(2) / 7),
              (-mp.mpf(2) / 5, mp.mpf(3) / 11))
    vs = [samples(r[j], b[j]) for j in (0, 1)]
    original, fourier = [], []
    for (u0, w0), (u1, w1) in product(samples(r[0], a[0]), samples(r[1], a[1])):
        # Equation (6), factoring just the two independent v sums.
        coefficient0 = u0 * matrix[0][0] + u1 * matrix[1][0] + g[0]
        coefficient1 = u0 * matrix[0][1] + u1 * matrix[1][1] + g[1]
        inner0 = mp.fsum(weight * phase(coefficient0 * v) for v, weight in vs[0])
        inner1 = mp.fsum(weight * phase(coefficient1 * v) for v, weight in vs[1])
        original.append(w0 * w1 * phase(f[0] * u0 + f[1] * u1 + c) * inner0 * inner1)

        # Equation (7), with xi = (R f, -R^(-1) b) and w = F(u,z) + h.
        u = (u0, u1)
        term = mp.mpf(1)
        for j in (0, 1):
            x = (u[j] - a[j]) / r[j]
            term *= mp.exp(-mp.pi * x**2) * phase(r[j] * f[j] * x)
            center = g[j] + sum(matrix[i][j] * u[i] for i in (0, 1))
            term *= mp.fsum(
                weight * phase((-b[j] / r[j]) * (r[j] * (z - center)))
                for z, weight in samples(1 / r[j], center)
            )
        fourier.append(term)
    prefactor = r[0] * r[1] * phase(c + f[0] * a[0] + f[1] * a[1])
    compare("bilinear Poisson (6)-(7)", mp.fsum(original), prefactor * mp.fsum(fourier))


def check_partial_poisson(compare):
    """An oblique dense sublattice. The dominant dual index is nonzero."""
    r = mp.mpf(8)
    alpha = mp.mpf(1) / 2 + 1 / r**2
    a, b = mp.mpf(2) / 7, -mp.mpf(3) / 8
    f, g, c = mp.mpf(5) / 11, mp.mpf(7) / 15, mp.mpf(2) / 17
    h = (-a / r, -r * g)
    xi = (r * f, -b / r)
    # F = [[1/r, 0], [-r*alpha, r]]. Use the unimodular columns (2,1), (1,0).
    d = (2 / r, r * (1 - 2 * alpha))
    v = (1 / r, -r * alpha)

    def dot(x, y):
        return x[0] * y[0] + x[1] * y[1]

    def add(x, k, y):
        return x[0] + k * y[0], x[1] + k * y[1]

    norm2 = dot(d, d)
    dual = (d[0] / norm2, d[1] / norm2)
    xi_index = dot(xi, d)
    # For |j| >= 5 the perpendicular distance exceeds 11. For |j| <= 4
    # the discarded direct and dual indices have distances above 11 as well.
    original = []
    for j in range(-4, 5):
        t = add(h, j, v)
        for i in range(-120, 121):
            w = add(t, i, d)
            original.append(mp.exp(-mp.pi * dot(w, w)) * phase(dot(xi, w)))
    target = mp.fsum(original)
    # Check the whole change of variables from (6), including the first
    # Poisson prefactor and the nontriangular choice of lattice basis.
    ys = samples(r, b)
    direct = mp.fsum(
        gx * phase(f * x + c)
        * mp.fsum(gy * phase((alpha * x + g) * y) for y, gy in ys)
        for x, gx in samples(r, a)
    )
    compare("oblique lattice (6)-(7)", direct, r * phase(c + f * a) * target)

    def partial(representative, sign_shift=1, sign_frequency=1):
        terms = []
        for j in range(-4, 5):
            t = add(h, j, representative)
            along = dot(dual, t)
            perp = add(t, -along, d)
            for k in range(-4, 5):
                # w = k d*, P xi = <xi,d> d*, <w,Pt> = k <d*,t>.
                square = dot(perp, perp) + (k - sign_frequency * xi_index)**2 / norm2
                angle = dot(xi, perp) + sign_shift * k * along
                terms.append(mp.exp(-mp.pi * square) * phase(angle))
        return mp.fsum(terms) / mp.sqrt(norm2)

    compare("partial Poisson (7)-(8)", target, partial(v))
    compare("change of representative", target, partial(add(v, 3, d)))
    # Guard against an example that is insensitive to either sign.
    for wrong in (partial(v, sign_shift=-1), partial(v, sign_frequency=-1)):
        if abs(target - wrong) < mp.mpf("0.01"):
            raise AssertionError("partial Poisson sign control is not discriminating")


def main():
    with mp.workdps(100):
        errors = {}
        tolerance = mp.mpf("1e-45")

        def compare(name, actual, expected):
            delta = abs(actual - expected)
            if not mp.isfinite(delta) or delta > tolerance:
                raise AssertionError(f"{name} absolute error {mp.nstr(delta, 12)}")
            errors.setdefault(name, []).append(delta)

        check_intervals(compare)
        check_gram(compare)
        check_poisson(compare)
        check_partial_poisson(compare)
        for name, values in errors.items():
            print(f"{name}: n = {len(values)}, max |error| = {mp.nstr(max(values), 6)}")
        print(f"PASS: {sum(map(len, errors.values()))} equalities and 2 negative controls")


if __name__ == "__main__":
    main()
