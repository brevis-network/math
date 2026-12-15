"""Exact fixed examples of a common rational lift in characteristic three.

Run with sage -python research/test_ternary_lift.py. No input is read.
Both original curves are in long Weierstrass form over F_81. The identities
are checked after clearing denominators in F_81[T], not by sampling T.

At T=1 the eliminated coordinates may have poles. We propagate a local
solution forward, keep a Laurent jet of the single remaining coordinate,
then correct its value at T=0. The reverse calculation uses a common
denominator. No global gcd of the large final coordinate polynomials is needed.
"""

from sage.all import GF, EllipticCurve, PolynomialRing, matrix

K = GF(81, name="u", modulus=[2, 0, 0, 2, 1])
u = K.gen()
R = PolynomialRing(K, "T")
T = R.gen()
F = R.fraction_field()
TAU = T - 1

# Completing the square gives Y²=X³+X²+1 and Y²=X³-X+1, respectively.
ORD = EllipticCurve(K, [1, 0, 1, 1, 0])
SUP = EllipticCurve(K, [1, 2, 1, 0, 0])
ORD_POINTS = (
    (u, u**3 + u**2 + u + 1),
    (u**2, u**3 + 2 * u**2 + 2 * u + 2),
    (u**3, 2 * u**2 + 2),
    (u + 2, u**3 + u),
)
EARLY = (
    ORD_POINTS[0],
    (2 * u**2 + u + 2, u**3 + 2 * u**2 + 2 * u + 1),
    (2 * u**2 + u + 1, u**3),
)
LATE = ORD_POINTS[:3] + ((u**3 + u**2 + 2 * u, 2 * u + 1),)
SUP_POINTS = ((0, 0), (1, 0), (2, 1), (u, u**3 + 2 * u**2 + u))
NODAL = (u, u + 1, u**2, u**2 + 1)


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def reciprocal_rank(ell):
    rows = [[(1 / e).polynomial()[j] for j in range(4)] for e in ell]
    return matrix(GF(3), rows).rank()


def normalized_model(E, shift):
    """Put X=x+shift and y=Y+(a1*X+a3)/2 for the input point (X,Y)."""
    a1, a2, a3, a4, a6 = E.a_invariants()
    a, b, c = a2 + a1**2 / 4, a4 + a1 * a3 / 2, a6 + a3**2 / 4
    mu = b - a * shift
    if not mu:
        raise ValueError("zero linear coefficient")
    h = a / mu
    nu = shift**3 + a * shift**2 + b * shift + c
    gamma = 1 - mu * h**2 + nu * h**3
    X = T + shift
    check(X**3 + a * X**2 + b * X + c == T**3 + mu * h * T**2 + mu * T + nu, "shift")
    check(gamma and E.discriminant() == -(mu**3) * gamma, "target discriminant")
    check(E.is_supersingular() == (h == 0), "curve type")
    return mu, h, nu, gamma


def normalized_point(E, P, shift, mu, h, nu):
    a1, a2, a3, a4, _ = E.a_invariants()
    a, b = a2 + a1**2 / 4, a4 + a1 * a3 / 2
    x, y = P[0] - shift, P[1] + (a1 * P[0] + a3) / 2
    check(y**2 == x**3 + mu * h * x**2 + mu * x + nu, "normalization")
    denominator = 1 - h * x
    check(mu * denominator == b - a * P[0], "invariant denominator")
    if not denominator:
        raise ValueError("point denominator")
    W, U = y / denominator, x / denominator
    ell = mu - h * W**2
    psi3 = E.division_polynomial(3)(P[0])
    check(ell * (b - a * P[0]) ** 2 == -mu * psi3, "three-division identity")
    if not ell:
        raise ValueError("zero local derivative")
    return W, U


def cube_root(f):
    """A cube in K(T) has numerator and denominator supported on 3Z."""

    def take(poly):
        support = poly.dict()
        check(all(j % 3 == 0 for j in support), "not a cube")
        # (c^27)^3=c in K.
        return R({int(j) // 3: c**27 for j, c in support.items()})

    result = F(take(f.numerator())) / take(f.denominator())
    check(result**3 == f, "cube root")
    return result


def at_zero(f):
    check(f.denominator()(0) != 0, "pole at the node")
    return f.numerator()(0) / f.denominator()(0)


def eliminate(ell, rhs):
    """At every level use the first remaining coordinate as the pivot."""
    steps = []
    while ell:
        initial = [at_zero(a) for a in ell]
        check(all(initial) and len(set(initial)) == len(initial), "colliding nodal pivots")
        scales = [cube_root(a - ell[0]) for a in ell[1:]]
        check(all(at_zero(s) for s in scales), "singular nodal scale")
        steps.append((ell[0], rhs[0], scales))
        # The new common term is minus the eliminated coordinate.
        rhs = [(b - rhs[0]) / s**3 for b, s in zip(rhs[1:], scales)]
        ell = [a / s**2 for a, s in zip(ell[1:], scales)]
    return steps


def compress(values, steps):
    for _, _, scales in steps[:-1]:
        values = [(w - values[0]) / s for w, s in zip(values[1:], scales)]
    check(len(values) == 1, "last coordinate")
    return values[0]


def precision(steps):
    """Budget local precision by orders at T=1.

    Forward differences lose at most max(0, ord(scale)) digits per level.
    Going back one step loses at most the largest pole order of a scale
    plus the pole order of the pivot coefficient. Cubing a positive-order
    error triples its order. One digit must survive at the original level.
    """
    backward, forward, profile = 1, 0, []
    for e, _, scales in steps:
        orders = [int(s.valuation(TAU)) for s in scales]
        backward += max(0, -int(e.valuation(TAU))) - min([0] + orders)
        forward += max([0] + orders)
        if orders:
            profile.append(tuple(orders))
    return backward, backward + forward, tuple(profile)


def local_solution(gamma, nu1, ell, rhs, U1, N):
    """Solve at T=1 with A_loc=-nu1. The local variable here denotes T-1."""

    def shifted(f):
        check(f.denominator() == 1, "initial coefficients are polynomials")
        return f.numerator()(T + 1).truncate(N)

    g = shifted(gamma)
    out = []
    for e, r, a in zip(ell, rhs, U1):
        l = shifted(e)
        b = shifted(r) - nu1
        check(l[0] and g[0] * a**3 + l[0] * a == b[0], "simple local root")
        inv = l.inverse_series_trunc(N)
        val, size = R(a), 1
        while size < N:
            size = min(N, size * 3)
            val = ((b - g * val**3) * inv).truncate(size)
        check(not (g * val**3 + l * val - b).truncate(N), "local root", N)
        out.append(F(val(TAU)))
    return out


def leaf_interpolation(leaf, initial, L):
    """Keep the pole part and all terms below (T-1)^L, then match at zero."""
    den = leaf.denominator()
    r = int(den.valuation(TAU))
    unit = (den // TAU**r)(T + 1)
    numerator = leaf.numerator()(T + 1).truncate(L + r)
    local = (numerator * unit.inverse_series_trunc(L + r)).truncate(L + r)
    jet = F(local(TAU)) / TAU**r
    free = jet + (initial - at_zero(jet)) * (1 - T) ** L
    check(at_zero(free) == initial, "leaf at zero")
    check((free - leaf).valuation(TAU) >= L, "leaf at one")
    return free, r


def recover(free, gamma, steps):
    """Represent the current coordinates with a common polynomial denominator."""
    den = free.denominator()
    pole = int(den.valuation(TAU))
    nums = [free.numerator()]
    for idx in reversed(range(1, len(steps))):
        e, r, _ = steps[idx]
        scales = steps[idx - 1][2]
        factor = e.denominator().lcm(r.denominator())
        for c in scales:
            factor = factor.lcm(c.denominator())
        d2 = den * den
        # Pivot = -A' = R'_0 - ell'_0 Z_0 - gamma Z_0^3.
        pivot = (
            r.numerator() * (factor // r.denominator()) * den * d2
            - e.numerator() * (factor // e.denominator()) * nums[0] * d2
            - gamma * nums[0] ** 3 * factor
        )
        nums = [pivot] + [
            pivot + s.numerator() * (factor // s.denominator()) * n * d2
            for s, n in zip(scales, nums)
        ]
        den = den * d2 * factor
        pole = 3 * pole + int(factor.valuation(TAU))

    # Test regularity by exact divisibility rather than evaluating 0/0.
    endpoint_factor = TAU**pole

    def cancel(poly):
        q, r = poly.quo_rem(endpoint_factor)
        check(not r, "failure to cancel the endpoint pole")
        return q

    den = cancel(den)
    nums = list(map(cancel, nums))
    e, r, _ = steps[0]
    A_num = gamma * nums[0] ** 3 + e.numerator() * nums[0] * den**2 - r.numerator() * den**3
    # U_i=nums[i]/den and A=A_num/den^3.
    return nums, den, A_num


def verify_family(E, points, shift, params, coeffs, W, ends, lift):
    """Verify both rational identities and all endpoint specializations."""
    mu1, h1, nu1, gamma1 = params
    gamma, mu, h = coeffs
    U0, U1 = ends
    nums, d, A = lift
    check(len(nums) == len(points) and d(0) and d(1), "regular U")
    d2, d3 = d**2, d**3
    nu = -A
    C = (gamma + mu * h**2) * d3 - nu * h**3
    # C and nu below are the respective numerators with denominator d^3.
    check(A(0) == 0 and A(1) == -nu1 * d3(1), "A endpoints")
    check(C(0) == d3(0) and C(1) == d3(1), "C endpoints")
    check((mu(0), h(0), gamma(0)) == (1, 1, 0), "nodal parameters")
    check((mu(1), h(1), gamma(1)) == (mu1, h1, gamma1), "target parameters")
    check(T**3 + T**2 + T == T * (T - 1) ** 2, "nodal equation")

    # Discriminant, multiplied by d^9. The terms divisible by 3 drop out.
    b2 = 4 * mu * h
    b4 = 2 * C * mu
    b8 = C**2 * (4 * mu * h * nu - mu**2 * d3)
    discriminant = -(b2**2) * b8 - 8 * b4**3
    check(discriminant == -(C**2) * mu**3 * gamma * d3, "discriminant identity")
    check(discriminant.valuation() == 1, "simple nodal fiber")
    check(discriminant(1) == E.discriminant() * d(1) ** 9, "target discriminant")

    for i, (P, w, n) in enumerate(zip(points, W, nums)):
        check(gamma * n**3 + (mu - h * w**2) * n * d2 == w**2 * d3 + A, "common A", i)
        check(n(0) == U0[i] * d(0) and n(1) == U1[i] * d(1), "U endpoints", i)
        b = d + h * n
        check(b(0) and b(1), "finite point", i)
        # x = (C/d^3)n/b, y = (C/d^3)w*d/b. Cancel the nonzero common
        # square (C/d^3)^2 and multiply the curve equation by d^3 b^3.
        check(
            (w * d) ** 2 * d3 * b
            == C * n**3 + mu * h * d3 * n * n * b + mu * d3 * n * b**2 + nu * b**3,
            "polynomial curve identity",
            i,
        )
        x0, y0 = n(0) / b(0), w(0) * d(0) / b(0)
        check(x0 == NODAL[i] ** 2 and y0 == (1 - x0) * NODAL[i], "nodal point", i)
        check(y0**2 == x0 * (x0 - 1) ** 2 and y0 != 0, "smooth nodal locus", i)
        x1, y1 = n(1) / b(1), w(1) * d(1) / b(1)
        X = x1 + shift
        Y = y1 - (E.a1() * X + E.a3()) / 2
        check(E(X, Y) == P, "long model recovered", i)
    return int(d.degree()), int(C.degree())


def run_case(label, E, coords, shift):
    points = [E(x, y) for x, y in coords]
    s = len(points)
    params = normalized_model(E, shift)
    mu1, h1, nu1, gamma1 = params
    W1, U1 = zip(*(normalized_point(E, P, shift, mu1, h1, nu1) for P in points))
    check(len({P[0] for P in points}) == s, "target abscissas")

    def blend(a, b):
        return F(a + (b - a) * T ** (3**s))

    gamma = F(gamma1 * T)
    mu, h = blend(1, mu1), blend(1, h1)
    W = [blend(a, b) for a, b in zip(NODAL, W1)]
    rhs = [w**2 for w in W]
    ell = [mu - h * r for r in rhs]
    steps = eliminate(ell, rhs)
    start = [a**2 / (1 - a**2) for a in NODAL[:s]]
    initial = at_zero(compress(list(map(F, start)), steps))
    L, N, profile = precision(steps)
    local = local_solution(gamma, nu1, ell, rhs, U1, N)
    leaf = compress(local, steps)
    free, pole = leaf_interpolation(leaf, initial, L)
    if not h1:
        check(all(z > 0 for z in profile[0]), "supersingular collision")
        check(U1[0] != U1[1] and pole > 0, "regular leaf would lose an endpoint")
    result = recover(free, gamma.numerator(), steps)
    degrees = verify_family(
        E,
        points,
        shift,
        params,
        (gamma.numerator(), mu.numerator(), h.numerator()),
        [w.numerator() for w in W],
        (start, U1),
        result,
    )
    print(
        f"{label} s={s} shift={shift} scale orders={profile} L={L} N={N} "
        f"leaf pole={pole} degrees(d,C_num)={degrees}"
    )
    return profile, pole


def controls():
    check(all(w and w**2 != 1 for w in NODAL), "admissible nodal choices")
    check(reciprocal_rank([1 - w**2 for w in NODAL]) == 4, "reciprocal rank")
    # Independence alone does not prevent a later pivot collision.
    bad = (u, u**2 + u + 1, u**3 + 2 * u + 1)
    ell = [1 - w**2 for w in bad]
    check(reciprocal_rank(ell) == 3, "independent reciprocals")
    collided = [a / (a - ell[0]) ** 54 for a in ell[1:]]
    check(collided == [u, u], "collision after the first pivot")
    try:
        normalized_model(ORD, K.zero())
    except ValueError as error:
        check(str(error) == "zero linear coefficient", "invalid shift")
    else:
        raise AssertionError("accepted a shift with mu=0")
    # A translation changes mu but fixes the exceptional abscissas.
    for shift in (K.one(), u):
        mu, h, nu, _ = normalized_model(ORD, shift)
        for P, expected in ((ORD(0, 0), "point denominator"), (ORD(2, 1), "zero local derivative")):
            try:
                normalized_point(ORD, P, shift, mu, h, nu)
            except ValueError as error:
                check(str(error) == expected, "wrong exceptional branch")
            else:
                raise AssertionError(("accepted exceptional point", P))
    check(not 3 * ORD(2, 1), "excluded three-torsion")
    print("Controls passed for the nodal collision, zero mu and two exceptional abscissas")


if __name__ == "__main__":
    controls()
    for size in (2, 3, 4):
        profile, pole = run_case("ordinary", ORD, ORD_POINTS[:size], u)
        check(not any(any(row) for row in profile) and not pole, "regular endpoint")
    first, _ = run_case("ordinary early collision", ORD, EARLY, K.one())
    check(first[0][0] > 0, "first-level collision")
    last, _ = run_case("ordinary late collision", ORD, LATE, u)
    check(not any(last[0] + last[1]) and last[2][0] > 0, "third-level collision")
    for size in (2, 3, 4):
        run_case("supersingular", SUP, SUP_POINTS[:size], u)
    print("PASS  8 common rational lifts, 25 points, both endpoints and polynomial identities")
