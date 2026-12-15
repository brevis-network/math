"""Two independent expressions for rank-four elliptic nets over fixed jets.

Run with sage -python. The determinant side uses only the curve, the four
abscissae, and the four initial ordinates. The theta side uses the integral
change of variables and a denominator-free expansion. No input is read.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod

from sage.all import GF, PowerSeriesRing

from integral_tate import formal_branch, solve_change, tate_coefficients
from tate_identities import (invariants, lambda_series, lambert_boxes, same, sign,
                             theta, triangular, x_and_derivative)


K = 12
RANK = 4
ZERO = (0,) * RANK


def ordinate(a, x, initial):
    """Coefficient-by-coefficient lifting using only the Weierstrass equation."""
    a1, a2, a3, a4, a6 = a
    L = a1*x + a3
    N = x**3 + a2*x**2 + a4*x + a6
    derivative = 2*initial + L[0]
    assert derivative and initial**2 + L[0]*initial == N[0]
    y = x.parent()(initial)
    S = x.parent().gen()
    for i in range(1, K+1):
        y += S**i * ((N-y*(y+L))[i]/derivative)
    same(y*(y+L), N, K)
    return y.add_bigoh(K+1)


def determinant(rows, R):
    """Division-free expansion by signed subsets, valid also at a relation."""
    minor = {0: R.one()}
    for row in rows:
        nxt = {}
        for positions, cofactor in minor.items():
            for j, entry in enumerate(row):
                bit = 1 << j
                if positions & bit or not entry:
                    continue
                target = positions | bit
                inversions = (positions >> (j+1)).bit_count()
                nxt[target] = (nxt.get(target, R.zero()) +
                               sign(inversions) * cofactor * entry)
        minor = nxt
    return minor.get((1 << len(rows))-1, R.zero())


def direct(a, xs, ys):
    """Construct the signed confluent determinant and its homogeneous quotients."""
    R = xs[0].parent()
    a1, a2, a3, _, a6 = a
    b2, b4, b6, b8 = invariants(a)[:4]

    @lru_cache(None)
    def local(i, positive, m, length):
        x = xs[i]
        # Independent local variable T = x' - x. Use power-series substitution.
        H = PowerSeriesRing(R, 'T', default_prec=m)
        T = H.gen().add_bigoh(m)
        X = x + T
        Y = H(ys[i] if positive else -ys[i] - a1*x - a3)
        L = a1*X + a3
        N = X**3 + a2*X**2 + a[3]*X + a6
        for j in range(1, m):
            delta = (N-Y*(Y+L))[j] / (2*Y[0] + L[0])
            Y += H(delta)*T**j
        for j in range(m):
            same((Y*(Y+L)-N)[j], R.zero(), K)
        columns = [H.one()]
        for pole in range(2, length+1):
            columns.append(X**(pole//2) if pole % 2 == 0 else X**((pole-3)//2)*Y)
        return [[f[j] for f in columns] for j in range(m)]

    @lru_cache(None)
    def W(v):
        if v == ZERO:
            return R.zero()
        m = tuple(map(abs, v))
        degree = sum(m)
        rows = []
        scalar = R.one()
        for i, n in enumerate(m):
            if not n:
                continue
            rows.extend(local(i, v[i] > 0, n, degree))
            eps = 1 if v[i] > 0 else -1
            Z = 2*ys[i]+a1*xs[i]+a3
            scalar *= (eps*Z)**triangular(n) * eps**(n*(degree+sum(m[i+1:])))
            for j in range(i+1, RANK):
                if v[i]*v[j] > 0:
                    scalar /= (xs[j]-xs[i])**(n*m[j])
        return scalar * determinant(rows, R)

    def C(v, b):
        X = (xs[0] * W(v)**2 -
             W((v[0]+1,) + v[1:]) * W((v[0]-1,) + v[1:]))
        Y = W(v)**2
        triple = (3*X**4+b2*X**3*Y+3*b4*X**2*Y**2+
                  3*b6*X*Y**3+b8*Y**4)
        if b == 3:
            return triple
        assert b == 5
        double = 4*X**3+b2*X**2*Y+2*b4*X*Y**2+b6*Y**3
        quadruple = (2*X**6+b2*X**5*Y+5*b4*X**4*Y**2+
                     10*b6*X**3*Y**3+10*b8*X**2*Y**4+
                     (b2*b8-b4*b6)*X*Y**5+(b4*b8-b6**2)*Y**6)
        return double**2 * quadruple - triple**3

    return W, C


def multiplicative(U, gamma, t):
    lam = lambda_series(t, K)
    fixed = tuple(theta(u, t, K) for u in U)
    pairs = {(i, j): theta(U[i]*U[j], t, K)
             for j in range(RANK) for i in range(j)}
    assert all(f[0] for f in fixed + tuple(pairs.values()))

    @lru_cache(None)
    def data(v):
        z = prod(u**e for u, e in zip(U, v))
        singles = [2*e**2-e*sum(v) for e in v]
        D = sum(singles) + sum(v[i]*v[j] for i, j in pairs)
        scale = ((gamma*lam)**D /
                 (prod(x**e for x, e in zip(fixed, singles)) *
                  prod(f**(v[i]*v[j]) for (i,j), f in pairs.items())))
        return z, scale

    def W(v):
        z, scale = data(v)
        return (theta(z, t, K) * scale / (gamma*lam) *
                prod(u**triangular(e) for u, e in zip(U, v)))

    def C(v, b):
        z, scale = data(v)
        return (lambert_boxes(z, b, t, K) / lam * scale**(b*b-1) *
                prod(u**(triangular(b*e)-triangular(e)) for u, e in zip(U, v)))

    return W, C


def fixture(q):
    k = GF(q, name='w')
    R = PowerSeriesRing(k, 'S', default_prec=K+1)
    S = R.gen().add_bigoh(K+1)
    if q in (53, 59):
        # The two primes exceed 3+7^2. A product of FOUR parameters can
        # nevertheless reduce to one at S=0, as exercised below.
        u = tuple(k(p-1)/k(p) for p in (2, 3, 5, 7))
        xs = tuple(z/(1-z)**2+(2*i+1)*S+(i+1)*S**2 for i, z in enumerate(u))
        a = (1+S+S**3, 3*S-2*S**2, 2*S+S**2, -S+S**2+S**3, S-S**3)
    else:
        # Exact relations U1*U2 = U3, U1*U4 = U2*U3 persist as series.
        w = k.multiplicative_generator()
        u = tuple(w**i for i in range(1, 5))
        A, B = w*(1+S+S**3), w**2*(1+S**2+S**4)
        xs = tuple(x_and_derivative(z, -S, K)[0] for z in (A, B, A*B, B**2))
        a = (R.one(), R.zero(), R.zero(), *tate_coefficients(-S, K))
    assert invariants(a)[-1][1] == -1
    assert len({x[0] for x in xs}) == RANK
    change = solve_change(R, a, K)
    choices = []
    for x,z in zip(xs, u):
        plus, minus = formal_branch(a, x, z, change, K)
        lifted = []
        for z0, (U, y) in zip((z, 1/z), (plus, minus)):
            Y = ordinate(a, x, z0**2/(1-z0)**3)
            same(Y, y, K)
            assert U[0] == z0
            lifted.append((U,Y))
        choices.append(lifted)
    return a, xs, change, choices


def check(q):
    a, xs, change, choices = fixture(q)
    gamma, t = change[0], change[-1]
    counts = Counter()
    for label in product((0,1), repeat=RANK):
        U, Y = zip(*(values[j] for values, j in zip(choices, label)))
        W, C = direct(a, xs, Y)
        Wt, Ct = multiplicative(U, gamma, t)
        counts['branches'] += 1
        special = [(1,-1,-1,-2), (1,2,-2,1), (1,1,-1,0), (1,-1,-1,1),
                   (-2,1,1,2), (3,-1,-1,1), (-4,2,-1,1)]
        tests = list(product((0,1), repeat=RANK)) + special
        for v in tests:
            w = W(v)
            same(w, Wt(v), K)
            counts['nets'] += 1
            if v != ZERO and not w[0]:
                counts['higher' if w else 'zero_jet'] += 1
            if v in special or v in (ZERO, (1,1,1,0), (1,1,1,1)):
                for b in (3, 5):
                    c = C(v, b)
                    same(c, Ct(v, b), K)
                    if v != ZERO and not w[0]:
                        assert bool(c[0]) == bool(t.parent().base_ring()(b))
                        counts['quotient_at_zero'] += 1
                    counts['quotients'] += 1

        # Twisting the all-odd triple changes neither polarization nor the
        # axis data, but disagrees with the actual rank-four determinant.
        v, v2 = (1,1,1,0), (1,1,-1,0)
        slope = (Y[1]-Y[0]) / (xs[1]-xs[0])
        x12 = slope**2 + a[0]*slope - a[1] - xs[0] - xs[1]
        same(W(v)*W(v2), xs[2] - x12, K)
        if W(v) and W(v2) and q != 16:
            def twisted(u):
                return sign(u[0]*u[1]*u[2]) * Wt(u)

            same(twisted(v)*twisted(v2), xs[2] - x12, K)
            same(twisted((1,1,0,0)), 1, K)
            same(twisted((0,0,1,0)), 1, K)
            assert W(v) != twisted(v)
            counts['sign_controls'] += 1
        if not any(label):
            if q in (53,59):
                v = special[0 if q == 53 else 1]
                assert not W(v)[0] and W(v)
            else:
                assert not W(special[2]) and not W(special[3])
                same(U[0]*U[1], U[2], K)
                same(U[0]*U[3], U[1]*U[2], K)
    assert counts['higher'] > 0
    if q not in (53,59):
        assert counts['zero_jet'] > 0
    if q != 16:
        assert counts['sign_controls'] > 0
    print('GF(%d)' % q, dict(counts), flush=True)
    return counts


if __name__ == '__main__':
    totals = sum((check(q) for q in (53,59,16,25,27)), Counter())
    print('PASS: rank four, through degree', K, dict(totals))

