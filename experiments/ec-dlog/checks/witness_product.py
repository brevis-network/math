"""Two fixed witness products through Tate expansion, projection and signed CRT.

Run with sage -python checks/witness_product.py. No input is read. The two
curves and all three indices are fixed, with Q=2P and [5]P=O in both cases.

The independent reference uses exact polynomials over QQ in a free module
of rank four. It certifies the actual denominator, degree and CRT height for
these examples. The second calculation uses theta series at auxiliary primes.
At one prime we also interpolate on a 4096-element coset in two ways.
The full-order interpolation uses already truncated W and C factors. The
ordinary representatives of the individual theta bases and all four boxes
are tested through S^3. A separate 16-frequency inversion checks rounding
on small scalar samples. Fast numerical lattice summation, asymptotic resource
bounds and the full-length flattened interpolation are outside this check.
"""

from collections import Counter
from functools import cache
from itertools import pairwise, permutations, product
from math import isqrt, prod

from net_identities import ConfluentNet
from sage.all import GF, QQ, ZZ, ComplexBallField, EllipticCurve, PolynomialRing, next_prime
from tate_identities import invariants, sign, triangular

CUTS = (0, 1, 2, 5)
INDICES = (0, 1, 2)
X = (2, 6)
# The chosen change of basis has W(e1-e2) = x2-x1 = 4.
# For each product its power is 16+59*i, and the power of -1 is 43-59*i.
# A single 4^134 clears all denominators here. A shift by 75 makes the
# exponents of the exterior sign base nonnegative.
DELTA_POWER = 134
SIGN_SHIFT = 75


def check(cond, *info):
    if not cond:
        raise AssertionError(info)


def factors(i, j):
    """The j-th telescope term in the new basis (P,-Q)."""
    a, b = CUTS[j : j + 2]
    middle = ((a + b) * i + 2, a + b)
    sides = [(c * i + 1, c) for k, c in enumerate(CUTS) if k not in (j, j + 1)]
    return middle, sides, b - a


@cache
def exponents(i, j):
    """J(a,b) = 4^(ab) (-1)^(b²-ab) for the columns (e1,-e2)."""
    middle, sides, mult = factors(i, j)
    pairs = [(middle, 1), ((i, 1), mult**2 - 1)] + [(v, 2) for v in sides]
    d = sum(n * a * b for (a, b), n in pairs)
    z = sum(n * (b * b - a * b) for (a, b), n in pairs)
    check((d, z) == (16 + 59 * i, 43 - 59 * i), "change of basis powers")
    return d, z


def family(s, extension):
    """Lift a6, y(P), y(-Q) and the two bases 4,-1 as in paper/tate.tex.

    We always have a1=1, a2=a3=0, a4=S and constant abscissas 2,6.
    For the extension case S specializes to a root of a²+3a+5 over F7.
    """
    if extension:
        return s + 5 * s**2 + 6 * s**3, (3 + s, 5 + 6 * s), (1 + s + 5 * s**2, 1 + 4 * s + 6 * s**2)
    return s + 19 * s**2, (s * 0 + 16, s * 0 + 3), (1 + 3 * s, 1 + 41 * s)


def direct_reference(extension):
    """Evaluate the net first in QQ[S,z,w] with z²=f, w²=g.

    z=2Y1+2 and w=2Y2+6. Only the four coordinates 1,z,w,zw are
    evaluated at the lifted target ordinates. This is a linear functional.
    """
    R = PolynomialRing(QQ, "S")
    s = R.gen()
    a6, ys, _ = family(s, extension)
    f, g = (4 * x**3 + x * x + 4 * s * x + 4 * a6 for x in X)
    a = R["a"].gen()
    B = a.parent().quotient(a * a - f, "z")
    b = B["b"].gen()
    D = b.parent().quotient(b * b - g, "w")
    z, w = D(B.gen()), D.gen()
    basis = (D.one(), z, w, z * w)

    def coords(F):
        return tuple(F.lift()[j].lift()[i] for j in range(2) for i in range(2))

    def linear(F):
        a, b = [2 * y + x for y, x in zip(ys, X)]
        return sum(c * v for c, v in zip(coords(F), (1, a, b, a * b)))

    check(linear(z * z) != linear(z) ** 2, "premature substitution would lose the relation")

    def div_z(F):
        out = D.zero()
        for c, v in zip(coords(F * z), basis):
            q, r = c.quo_rem(f)
            check(not r, "polynomial quotient")
            out += D(q) * v
        check(out * z == F, "division by z")
        return out

    def small(v):
        # Local jets in the complex uniformization parameter satisfy
        # x'=-Z and Z'=-(6x²+x+2S). The rows already include the local
        # parameter change. At most four rows are required as recurrence seeds.
        size = sum(map(abs, v))
        if not size:
            return D.zero()
        rows = []
        scalar = QQ(1)
        if v[0] * v[1] < 0:
            scalar *= QQ(4) ** (v[0] * v[1])
        for i, (k, xx, zz) in enumerate(zip(v, X, (z, w))):
            eps = 1 if k > 0 else -1
            m = abs(k)
            scalar *= sign(triangular(m)) * eps ** (m * (size + sum(map(abs, v[i + 1 :]))))
            xs, zs = [D(xx)], [eps * zz]
            for j in range(m):
                x2 = sum(xs[r] * xs[j - r] for r in range(j + 1))
                one = D(int(j == 0))
                rows.append((one, xs[j], (zs[j] - xs[j]) * QQ(1) / 2, x2)[:size])
                xs.append(-zs[j] * (QQ(1) / (j + 1)))
                zs.append(-(6 * x2 + xs[j] + 2 * s * one) * (QQ(1) / (j + 1)))
        value = D.zero()
        for perm in permutations(range(size)):
            inv = sum(c > d for i, c in enumerate(perm) for d in perm[i + 1 :])
            value += sign(inv) * prod(rows[i][c] for i, c in enumerate(perm))
        return scalar * value

    @cache
    def W(v):
        # This is 4^(ab) W_(a,b). Its quadratic scaling preserves Ward's
        # identity. The only nonconstant divisor in the halving step is z.
        if sum(map(abs, v)) <= 4:
            return small(v)
        a = tuple(k % 2 for k in v)
        if a == (0, 0):
            a = (2, 0)
        plus = tuple((k + j) // 2 for k, j in zip(v, a))
        minus = tuple((k - j) // 2 for k, j in zip(v, a))

        def twin(u):
            x, y = u
            return W((x + 1, y)) * W((x - 1, y))

        num = twin(plus) * W(minus) ** 2 - twin(minus) * W(plus) ** 2
        if a == (2, 0):
            return div_z(num)
        return num * (QQ(1) / 4 if a == (1, 1) else QQ(1))

    check(W((1, 1)) == 4 and W((1, -1)) == 1 and W((2, 0)) == z, "net scales")
    all_terms = {}
    max_degree = 0
    for i in INDICES:
        v = (i, 1)
        v2 = W(v) ** 2
        x = 2 * v2 - W((i + 1, 1)) * W((i - 1, 1))
        C3 = (
            3 * x**4 + x**3 * v2 + 6 * s * x * x * v2**2 + 12 * a6 * x * v2**3 + (a6 - s**2) * v2**4
        )
        check(W(v) != 0 and C3 * W(v) == W((3 * i, 3)), "generic triple")
        total = D.zero()
        for j in range(3):
            middle, sides, mult = factors(i, j)
            term = W(middle) * prod(W(u) ** 2 for u in sides)
            if mult == 3:
                term *= C3
            total += term
            max_degree = max(
                max_degree, max(int(g.degree()) for g in coords(term)) + 2 * int(extension)
            )
            exponent, _ = exponents(i, j)
            cleared = term * 4 ** (DELTA_POWER - exponent)
            # Convert from 1,z,w,zw to 1,Y1,Y2,Y1Y2 before testing integrality.
            c0, c1, c2, c3 = coords(cleared)
            parts = (c0 + 2 * c1 + 6 * c2 + 12 * c3, 2 * c1 + 12 * c3, 2 * c2 + 4 * c3, 4 * c3)
            check(
                all(a.denominator() == 1 for q in parts for a in q.list()),
                "integral coordinates",
                i,
                j,
            )
            all_terms[i, j] = linear(cleared).change_ring(ZZ)

        # Cross-multiply in the polynomial algebra, before specialization
        # at which W(2,1) vanishes.
        end = W((5 * i, 5)) * W((5 * i + 2, 5)) * prod(W((i * k + 1, k)) ** 2 for k in (1, 2))
        check(total * W(v) == end, "telescope")
    return all_terms, max_degree


def auxiliary(ell, prec, extension, save):
    """Work in F_ell[S] modulo S^prec. No nonzero node is substituted here."""
    base = GF(ell)
    P = PolynomialRing(base, "S")
    s = P.gen()
    zero, one = P.zero(), P.one()

    def m(x, y, n=prec):
        return x.multiplication_trunc(y, n)

    def inv(x, n=prec):
        return x.inverse_series_trunc(n)

    def pw(x, k, n=prec):
        if k < 0:
            return inv(x, n).power_trunc(-k, n)
        return x.power_trunc(k, n)

    def combine(*ps):
        out = one
        for p in ps:
            out = m(out, p)
        return out

    def comp(x, y):
        return x.compose_mod(y, s**prec)

    a6, ys, external = family(s, extension)
    b2, _, _, _, c4, c6, disc = invariants((one, zero, zero, s, a6))
    inv12 = base(12) ** -1
    sums = []
    for power in (3, 5):
        coeffs = [0] * prec
        for i in range(1, prec):
            for j in range(i, prec, i):
                coeffs[j] += i**power
        sums.append(P(coeffs))
    aT = (one, zero, zero, -5 * sums[0], -inv12 * (5 * sums[0] + 7 * sums[1]))
    _, _, _, _, c4t, c6t, dt = invariants(aT)
    # Formal reversion and fourth-root Newton iteration at constant term 1.
    ratio = m(dt, pw(c4t, -3))
    t = comp(ratio.revert_series(prec), m(disc, pw(c4, -3)))
    check(t[1] == -1, "Tate parameter")
    ratio = m(c4, inv(comp(c4t, t)))
    gamma = one
    size = 1
    while size < prec:
        size = min(2 * size, prec)
        gamma = (3 * gamma + m(ratio, pw(gamma, -3, size), size)) * base(4) ** -1
    check(pw(gamma, 4) == ratio and c6.truncate(prec) == m(pw(gamma, 6), comp(c6t, t)), "scale")
    tp = [one]
    for j in range(1, prec):
        tp.append(m(tp[-1], t))
    geometric = [None] + [m(z, inv(1 - z)) for z in tp[1:]]

    def xz(u, n):
        # X(U,t) and U*dX/dU. For each k sum t^(ak) over a>=1 first.
        # The factor t^k permits truncation of U^(+/-k) modulo S^(n-k).
        v = inv(u, n)
        x = m(u, pw(1 - u, -2, n), n)
        z = m(x, m(1 + u, inv(1 - u, n), n), n)
        u_k, v_k = one, one
        for k in range(1, n):
            u_k, v_k = m(u_k, u, n - k), m(v_k, v, n - k)
            x += k * m(geometric[k], u_k + v_k - 2, n)
            z += k * k * m(geometric[k], u_k - v_k, n)
        return x, z

    branches = []
    for xi, lift_y, prime in zip(X, ys, (2, 3)):
        target = m(P(xi) + inv12 * b2, pw(gamma, -2)) - inv12
        u = P(base(prime - 1) / prime)
        size = 1
        while size < prec:
            size = min(2 * size, prec)
            x, z = xz(u, size)
            u += m(target - x, m(u, inv(z, size), size), size)
        x, z = xz(u, prec)
        check(target == x, "Tate X")
        y = (m(pw(gamma, 3), z) - xi) * base(2) ** -1
        check(m(y, y) + xi * y == xi**3 + xi * s + a6, "branch equation")
        v, h = inv(u), -xi - y
        check(y[0] == prime * (prime - 1) ** 2 and h[0] == -xi - y[0], "nodal roots")
        weight = m(lift_y - h, inv(y - h))
        check(m(weight, y) + m(1 - weight, h) == lift_y, "two-point projection")
        branches.append(((u, y, weight), (v, h, one - weight)))
    js = list(range(isqrt(2 * prec) + 1))
    js = [j for j in js if triangular(j + 1) < prec]
    terms = [sign(j) * tp[triangular(j + 1)] for j in js]
    lam = sum((2 * j + 1) * p for j, p in enumerate(terms))

    def theta(z):
        y, out, pos, neg = inv(z), zero, z, one
        for term in terms:
            out += m(term, neg - pos)
            pos, neg = m(pos, z), m(neg, y)
        return out

    def quotient(z):
        # Lambda * H_3. Sum each k-tail as a geometric series with ratio
        # t^j z or t^j / z. Neither reciprocal uses Theta(z,t).
        v = inv(z)
        z3 = pw(z, 3)
        zi3 = pw(v, 3)
        hi = lo = one
        total = zero
        window = zero
        correction = zero
        for j, term in enumerate(terms):
            if j == 0:
                window = one
            else:
                hi, lo = m(hi, z3), m(lo, zi3)
                window += hi + lo
                first = inv(1 - m(tp[j], z))
                second = m(v, inv(1 - m(tp[j], v)))
                correction += m(term, first - second)
            total += m(term, window)
        total = m(total, 1 + z + m(z, z)) + m(theta(z3), correction)
        h = m(total, inv(lam))
        check(m(h, theta(z)) == theta(z3), "Lambert")
        return h

    def branch_net(bases):
        @cache
        def net(vv, r=0):
            a, b = vv
            es = frame(vv, r)
            out = one
            for base_poly, e in zip(bases, es):
                out = m(out, pw(base_poly, e))
            z = m(pw(bases[1], a), pw(bases[2], b))
            return m(out, quotient(z) if r else theta(z))

        return net

    records = {}
    output = {(i, j): zero for i in INDICES for j in range(3)}
    for (u, y, wy), (v, h, wh) in product(*branches):
        family_bases = (m(gamma, lam), u, v, theta(u), theta(v), theta(m(u, v)))
        W = branch_net(family_bases)
        check(W((1, 0)) == W((0, 1)) == W((1, 1)) == one, "units")
        check(W((2, 0)) == 2 * y + X[0] and W((0, 2)) == 2 * h + X[1], "sign")
        check(W((1, -1)) == 4, "difference")
        chunks = {}
        for i in INDICES:
            for j in range(3):
                middle, sides, b = factors(i, j)
                chunks[i, j] = (W(middle),) + tuple(W(vv) for vv in sides for _ in range(2))
                if b == 3:
                    chunks[i, j] += (W((i, 1), 3),)
                f = combine(*chunks[i, j])
                out = combine(f, wy, wh) * base(4) ** DELTA_POWER
                output[i, j] += out
        if save:
            # Retain all factors for the two additional scalar interpolation tests.
            records[(int(y[0]), int(h[0]))] = (
                family_bases + (lam,),
                t,
                external,
                chunks,
                m(wy, wh),
            )
    if save:
        check(len(records) == 4, "all joint branches")
    return output, records


def frame(v, r=0):
    """Exponents of gamma*Lambda, U, V, Theta(U), Theta(V), Theta(UV)."""
    a, b = v
    A, B, C = a * a - a * b, b * b - a * b, a * b
    k = r * r - 1 if r else 1
    return (
        k * (A + B + C) - int(not r),
        triangular(r * a) - triangular(a) if r else triangular(a),
        triangular(r * b) - triangular(b) if r else triangular(b),
        -k * A,
        -k * B,
        -k * C,
    )


@cache
def windows(k):
    # Literal finite windows. Include high-degree terms that will be
    # discarded only after the ordinary polynomial has been interpolated.
    ordinary = [(sign(l), triangular(l), l) for l in range(-k, k + 2)]
    lambert = []
    for left, right, bit, r in product(range(k + 1), range(k + 1), range(2), range(3)):
        j = left + right + bit
        lambert.append((sign(j), triangular(j + 1), 3 * (left - right) + r))
    for l, nu, b in product(range(-k, k + 2), range(1, k + 1), range(k + 1)):
        power = triangular(l) + triangular(nu + 1) + nu * b
        lambert.extend(((sign(l + nu), power, 3 * l + b), (-sign(l + nu), power, 3 * l - b - 1)))
    return ordinary, lambert


def plan(j, k):
    """Choose one vector of exponent shifts for all three i at fixed j."""
    shapes = windows(k)
    terms = []
    shift = [0] * 7
    for i in INDICES:
        mid, side, b = factors(i, j)
        labels = [(mid, False)] + [(v, False) for v in side for _ in range(2)]
        if b == 3:
            labels.append(((i, 1), True))
        total = [0] * 7
        lo = [0] * 7
        hi = [0] * 7
        t_max = 0
        for point, is_c in labels:
            a, b = point
            coeff = frame(point, 3 if is_c else 0) + (-int(is_c),)
            total = [x + y for x, y in zip(total, coeff)]
            t_max += max(s[1] for s in shapes[is_c])
            for pos, v in enumerate((a, b), 1):
                lo[pos] += min(s[2] * v for s in shapes[is_c])
                hi[pos] += max(s[2] * v for s in shapes[is_c])
        shift = [max(s, -a - b) for s, a, b in zip(shift, total, lo)]
        terms.append((labels, total, hi, t_max))
    degree = max(
        k * (sum(total) + sum(hi) + 2 * sum(shift) + t_max + DELTA_POWER)
        for labels, total, hi, t_max in terms
    )
    return shift, terms, degree


SPECIAL = 2013265921
NODES = 4096


def interpolate(R, values, root, offset):
    """Exact inverse radix-two transform on offset times a root subgroup."""
    n = len(values)
    seq = list(values)
    j = 0
    for i in range(1, n):
        bit = n // 2
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if j > i:
            seq[j], seq[i] = seq[i], seq[j]
    size = 2
    while size <= n:
        g = pow(root, -(n // size), SPECIAL)
        half = size // 2
        for base in range(0, n, size):
            phase = 1
            for i in range(base, base + half):
                a, b = seq[i], seq[i + half] * phase
                seq[i], seq[i + half] = (a + b) % SPECIAL, (a - b) % SPECIAL
                phase = phase * g % SPECIAL
        size *= 2
    mult, step = pow(n, -1, SPECIAL), pow(offset, -1, SPECIAL)
    for i in range(n):
        seq[i] = seq[i] * mult % SPECIAL
        mult = mult * step % SPECIAL
    return R(seq)


def grid(polys):
    """GCD tests certify that no listed polynomial vanishes on the coset."""
    n = NODES
    R = polys[0].parent()
    s = R.gen()
    root = pow(31, (SPECIAL - 1) // n, SPECIAL)
    check(pow(root, n // 2, SPECIAL) == SPECIAL - 1, "root")
    for b in range(1, 200):
        modulus = s**n - pow(b, n, SPECIAL)
        if all(modulus.gcd(p).degree() == 0 for p in polys):
            return (
                root,
                b,
                tuple(R.base_ring()(b * pow(root, i, SPECIAL) % SPECIAL) for i in range(n)),
            )
    raise AssertionError("no coset")


def stage_sums(external, chunks, prec):
    """Interpolate each sum over i using full-order W, C representatives."""
    R = external[0].parent()
    lists = {}
    for (i, j), factors_ in chunks.items():
        d, z = exponents(i, j)
        lists[i, j] = factors_ + (external[0] ** d * external[1] ** (z + SIGN_SHIFT),)
    roots = tuple(dict.fromkeys(f for row in lists.values() for f in row))
    root, off, pts = grid(roots)
    vals = {f: [int(f(x)) for x in pts] for f in roots}
    result = []
    for j in range(3):
        acc = [0] * NODES
        independent = R.zero()
        for i in INDICES:
            factors_ = lists[i, j]
            check(sum(f.degree() for f in factors_) < NODES, "staged degree")
            row = [prod(s) % SPECIAL for s in zip(*(vals[f] for f in factors_))]
            acc = [(a + b) % SPECIAL for a, b in zip(acc, row)]
            independent += prod(factors_)
        H = interpolate(R, acc, root, off)
        check(H == independent and H.degree() >= prec, "full interpolation")
        result.append(H.truncate(prec))
    return result


def flattened(family_bases, t, external, k):
    """Separately interpolate the ordinary *base* expansion at short order k.

    The inverse of a unit is lifted as its own polynomial representative.
    Negative powers used temporarily in a scalar window are exactly cancelled
    by positive powers in the common shift, as all sampled bases are units.
    """
    R = t.parent()
    bs = tuple(b.truncate(k + 1) for b in family_bases)
    inverses = tuple(b.inverse_series_trunc(k + 1) for b in bs)
    check(any(b * q != 1 for b, q in zip(bs, inverses)), "inverse representatives")
    t = t.truncate(k + 1)
    root, off, pts = grid(bs + inverses + external + (t,))
    plans = [plan(j, k) for j in range(3)]
    shapes = windows(k)
    t_max = max(a[1] for terms in shapes for a in terms)
    ranges = [(min(a[2] for a in terms), max(a[2] for a in terms)) for terms in shapes]
    totals = [[] for _ in range(3)]
    for x in pts:
        bval = tuple(int(b(x)) for b in bs)
        ivals = tuple(int(b(x)) for b in inverses)
        tval = int(t(x))
        powers = [1]
        for _ in range(t_max):
            powers.append(powers[-1] * tval % SPECIAL)
        outer = [int(b(x)) for b in external]

        @cache
        def scalar_window(v, is_c, bval=bval, powers=powers):
            a, b = v
            z = (pow(bval[1], a, SPECIAL) * pow(bval[2], b, SPECIAL)) % SPECIAL
            lo, hi = ranges[is_c]
            zp = [pow(z, lo, SPECIAL)]
            for _ in range(hi - lo):
                zp.append(zp[-1] * z % SPECIAL)
            return sum(sign_ * powers[d] * zp[h - lo] for sign_, d, h in shapes[is_c]) % SPECIAL

        for j, (shift, terms, degree) in enumerate(plans):
            check(degree < NODES, "flat degree")
            correction = prod(pow(v, a, SPECIAL) for v, a in zip(ivals, shift)) % SPECIAL
            total = 0
            for i, (labels, exps, _, _) in enumerate(terms):
                d, z = exponents(i, j)
                ext = pow(outer[0], d, SPECIAL) * pow(outer[1], z + SIGN_SHIFT, SPECIAL)
                f0 = prod(pow(v, a + c, SPECIAL) for v, a, c in zip(bval, exps, shift))
                total += ext * f0 * prod(scalar_window(*args) for args in labels)
            totals[j].append(correction * total % SPECIAL)
    result = []
    for vals, (_, _, bound) in zip(totals, plans):
        H = interpolate(R, vals, root, off)
        check(k < H.degree() <= bound, "flat interpolation", H.degree(), bound)
        result.append(H.truncate(k + 1))
    return result


def interpolation_checks(records, prec):
    acc = None
    for bases, t, external, chunks, coef in records.values():
        staged = stage_sums(external, chunks, prec)
        flat = flattened(bases, t, external, 3)
        check(flat == [h.truncate(4) for h in staged], "same first four coefficients")
        if acc is None:
            acc = [t.parent().zero() for _ in range(3)]
        for j in range(3):
            acc[j] += (coef * staged[j]).truncate(prec) * t.parent().base_ring()(4) ** DELTA_POWER
    return acc


def scalar_inversion(extension):
    """Check the integer Fourier identity of paper/arithmetic.tex at ell=17.

    Here one nonvanishing point per branch suffices. This prime is only
    used for a pointwise comparison, never for interpolation or CRT.
    """
    _, records = auxiliary(17, 4, extension, True)
    ring = ComplexBallField(128)
    root = (ring.pi() * ring.gen(0) / 8).exp()
    phases = [root**j for j in range(16)]
    representatives = [pow(3, j, 17) for j in range(16)]
    logs = {a: j for j, a in enumerate(representatives)}
    negative = [
        sum(a * phases[-j * r % 16] for j, a in enumerate(representatives)) for r in range(16)
    ]
    shapes = windows(3)
    checks = 0
    for bases, t, exterior, _, _ in records.values():
        inverses = tuple(b.inverse_series_trunc(4) for b in bases)
        polys = bases + inverses + exterior + (t,)
        x = next(a for a in range(1, 17) if all(poly(a) for poly in polys))
        values = [int(poly(x)) for poly in polys]
        for j in range(3):
            shifts, terms, _ = plan(j, 3)
            positive = [ring.zero()] * 16
            target = 0
            for i, (labels, powers, _, _) in enumerate(terms):
                d, z = exponents(i, j)
                fixed = [a + b for a, b in zip(powers, shifts)] + shifts + [d, z + SIGN_SHIFT]
                fixed_value = prod(pow(a, e, 17) for a, e in zip(values[:-1], fixed)) % 17
                # Left side. Count literal products by their residues 1,...,16.
                histogram = Counter({fixed_value: 1})
                # Right side. Add the exponents of the individual bases.
                constant = sum(logs[a] * e for a, e in zip(values[:-1], fixed))
                modes = [phases[r * constant % 16] for r in range(16)]
                for (a, b), is_c in labels:
                    z_value = pow(values[1], a, 17) * pow(values[2], b, 17) % 17
                    z_log = a * logs[values[1]] + b * logs[values[2]]
                    counts, exps = Counter(), Counter()
                    for sig, power, index in shapes[is_c]:
                        counts[sig * pow(values[-1], power, 17) * pow(z_value, index, 17) % 17] += 1
                        exps[(logs[sig % 17] + power * logs[values[-1]] + index * z_log) % 16] += 1
                    fresh = Counter()
                    for u, mass in histogram.items():
                        for v, mult in counts.items():
                            fresh[u * v % 17] += mass * mult
                    histogram = fresh
                    for r in range(16):
                        modes[r] *= sum(count * phases[r * e % 16] for e, count in exps.items())
                target += sum(a * mass for a, mass in histogram.items())
                positive = [a + b for a, b in zip(positive, modes)]
            answer = sum(a * b for a, b in zip(negative, positive)) / 16
            check(target in answer.real() and 0 in answer.imag(), "Fourier enclosure")
            check(
                4 * answer.real().rad() < 1 and answer.real().mid().round() == target,
                "Fourier rounding",
            )
            checks += 1
    check(checks == 12, "scalar sample count")


def add_weights(raw, extension):
    """The two outside weights depend only on i, not on the branch."""
    s = raw[0, 0].parent().gen()
    _, _, external = family(s, extension)
    result = {}
    for (i, j), f in raw.items():
        d, z = exponents(i, j)
        result[i, j] = f * external[0] ** d * external[1] ** (z + SIGN_SHIFT)
    for j in range(3):
        result[None, j] = sum(result[i, j] for i in INDICES)
    return result


def field_fixture(extension):
    if extension:
        field = GF(49, name="a", modulus=[5, 3, 1])
        alpha = field.gen()
        curve = EllipticCurve(field, [1, 0, 0, alpha, -4 * alpha - 19])
        P, Q = curve(2, alpha + 3), curve(6, alpha + 3)
    else:
        field = GF(43)
        alpha = field.one()
        curve = EllipticCurve(field, [1, 0, 0, 1, 20])
        P, Q = curve(2, 16), curve(6, 34)
    a6, ys, outer = family(alpha, extension)
    check(P.order() == 5 and Q == 2 * P, "fixed inputs")
    check(a6 == curve.a6() and ys == (P[1], (-Q)[1]) and outer == (field(4), field(-1)), "lifts")
    return field, alpha, ConfluentNet(curve, (P, Q)), ConfluentNet(curve, (P, -Q))


def field_comparison(restored, extension):
    """Use the original x-coordinate confluent formula and Sage division polynomials."""
    field, alpha, old, new = field_fixture(extension)
    common = field(4) ** DELTA_POWER * field(-1) ** SIGN_SHIFT

    def apply(f):
        return sum(field(c) * alpha**j for j, c in enumerate(f.list())) / common

    rows = {key: apply(f) for key, f in restored.items()}
    hits = []
    fixed = (
        ((0, 1, 6), (6 * alpha + 2, alpha + 5, 0), (5, 5, 1))
        if extension
        else ((0, 25, 18), (18, 25, 0), (17, 17, 8))
    )
    for i in INDICES:
        V = (i, -1)

        for j, (a, b) in enumerate(pairwise(CUTS)):
            expected = (
                old.W(((a + b) * i + 2, -a - b))
                * old.C(b - a, V)
                * prod(old.W((d * i + 1, -d)) ** 2 for d in CUTS if d not in (a, b))
            )
            d, z = exponents(i, j)
            middle, side, r = factors(i, j)
            shifted = field(4) ** d * field(-1) ** z * new.W(middle) * new.C(r, (i, 1))
            shifted *= prod(new.W(t) ** 2 for t in side)
            check(shifted == expected == rows[i, j], "field", i, j, expected, rows[i, j])
        total = sum(rows[i, j] for j in range(3))
        terminal = (
            old.C(5, V) * old.W((5 * i + 2, -5)) * prod(old.W((a * i + 1, -a)) ** 2 for a in (1, 2))
        )
        check(
            total == terminal and bool(total) == (not old.point(V)) == (i == 2), "support", i, total
        )
        row = tuple(rows[i, j] for j in range(3))
        check(row == fixed[i], "fixed rows", i)
        print(f"GF({field.order()})  i={i}  terms={row}  Omega={total}")
        hits.append(total)
    # (2,-1) is both the vanished interior index at i=1 and the
    # nontrivial zero of the denominator of the quotient at i=2.
    check(old.W((2, -1)) == 0 and old.C(3, (2, -1)) != 0, "regular quotient")
    for j in range(3):
        check(rows[None, j] == sum(rows[i, j] for i in INDICES), "recovered partial sums")
    check(sum(rows[None, j] for j in range(3)) == hits[2], "sum")
    return hits[2]


def run_case(extension):
    scalar_inversion(extension)
    raw, horiz = direct_reference(extension)
    refs = add_weights(raw, extension)
    # Keep two extra zero coefficients past the exact degree certificate.
    n = int(max(p.degree() for p in refs.values())) + 3
    check(n == (517 if extension else 301), "final degree")
    height = max(sum(abs(c) for c in p.list()) for p in refs.values())
    primes = [SPECIAL]
    modulus = SPECIAL
    ell = 2**59
    while modulus <= 8 * height:
        ell = int(next_prime(ell))
        primes.append(ell)
        modulus *= ell
    residues = []
    for ell in primes:
        primary = ell == SPECIAL
        # The first prime checks the full weighted interpolation. At the
        # others, reconstruct the shorter projected polynomials first, then
        # multiply by the exterior lift in the ordinary polynomial ring.
        prec = n if primary else horiz + 3
        projected, records = auxiliary(ell, prec, extension, primary)
        for key, poly in projected.items():
            check(poly == poly.parent()(raw[key]), "unweighted projection", ell, key)
        values = add_weights(projected, extension)
        if primary:
            aggregate = interpolation_checks(records, prec)
            for j in range(3):
                check(values[None, j] == aggregate[j], "interpolated sums")
                values[None, j] = aggregate[j]
        for key, target in refs.items():
            check(values[key] == values[key].parent()(target), "target", ell, key)
        residues.append(values)
    # Explicit CRT, with a dyadic estimate of the quotient as in the paper.
    # Check every signed coefficient and its separate reduction mod p.
    restored = {}
    cofactors = [modulus // p for p in primes]
    inverses = [pow(q, -1, p) for q, p in zip(cofactors, primes)]
    scale = 1 << ((8 * len(primes) - 1).bit_length())
    p = 7 if extension else 43
    for key, target in refs.items():
        coeffs = []
        for j in range(n):
            us = [int(row[key][j]) * a % r for row, a, r in zip(residues, inverses, primes)]
            total = sum(scale * u // r for u, r in zip(us, primes))
            correction = (total + scale // 2) // scale
            c = sum(u * q for u, q in zip(us, cofactors)) - correction * modulus
            residue = (
                sum(u * (q % p) for u, q in zip(us, cofactors)) - correction * (modulus % p)
            ) % p
            check(8 * abs(c) < modulus and c == target[j] and residue == c % p, "signed CRT")
            coeffs.append(c)
        restored[key] = target.parent()(coeffs)
    check(any(c < 0 for f in restored.values() for c in f.list()), "signed coefficients")
    print(
        f"degree={n - 3}  primes={len(primes)}  CRT bits={modulus.bit_length()}  checked coefficients={n * len(restored)}"
    )
    return field_comparison(restored, extension)


if __name__ == "__main__":
    check(run_case(False) == 42, "prime-field weight")
    check(run_case(True) == 4, "extension-field weight")
    print(
        "PASS  2 fixed products, 3 terms at each of 3 indices, 4 branches, "
        "4096-node checks, 24 scalar Fourier enclosures"
    )
