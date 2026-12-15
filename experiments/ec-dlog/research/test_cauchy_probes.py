"""Confluence and finite-field moment checks for cauchy-probes.md."""
from collections import Counter
from itertools import combinations, product
from math import comb
from sage.all import GF, PolynomialRing, prod, set_random_seed, matrix, vector


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def pow_series(f, n, prec):
    R = f.parent()
    r, t = R.one(), R.gen()
    if n < 0:
        f = f.inverse_mod(t**prec)
        n = -n
    while n:
        if n % 2:
            r = (r*f).truncate(prec)
        f = (f*f).truncate(prec)
        n //= 2
    return r


def probes(k, xs, ys, tables, us, lam, st, P=1, correction=False):
    R = PolynomialRing(k, 't')
    t = R.gen()
    m = len(ys)
    top = m*P
    ref, full = k.zero(), R.zero()
    for terms in product(*tables):
        v = [a for a, w in terms]
        z = prod([w for a, w in terms], k.one())
        for i, j in combinations(range(len(xs)), 2):
            z *= (xs[i]-xs[j])**(P*dot(v[i], v[j]))
        lin = [a + sum(k(dot(u, b))/(y-x)**P for x, b in zip(xs, v))
               for y, u, a in zip(ys, us, lam)]
        expected = z*prod(lin)
        if correction:
            assert m == 2
            expected += z*k(dot(*us))/(ys[0]-ys[1])**(2*P)
        ref += expected
        # Direct expansion of all 4^m possibilities, keeping unmatched pairs.
        one_case = R.zero()
        for bits in product((0, 1), repeat=2*m):
            valuation = 0
            f = R(z)
            X = [R(x) for x in xs]
            V = list(v)
            for j, (y, u) in enumerate(zip(ys, us)):
                g = P*dot(u, u)
                a, b = bits[2*j:2*j+2]
                valuation += (g//2)*(a+b)-g*a*b
                if a:
                    X.append(R(y))
                    V.append(tuple(-l for l in u))
                if b:
                    X.append(y+t)
                    V.append(u)
                    f *= 1+lam[j]*t**P
            if valuation > top:
                continue
            J = top-valuation+1
            for i, j in combinations(range(len(X)), 2):
                if j < len(xs):
                    continue
                dx = X[i]-X[j]
                if dx[0]:
                    f = (f*pow_series(dx, P*dot(V[i], V[j]), J)).truncate(J)
                else:
                    assert dx == t
            one_case += t**valuation*f.truncate(J)
            st['terms'] += 1
        assert one_case == expected*t**top
        full += one_case
        st['checks'] += 1
    assert full == ref*t**top
    if correction:
        # Here the naive product formula fails on every original term of nonzero weight.
        assert dot(*us) % 2 == 1
        st['counter'] += 1
    elif P > 1:
        st['power'] += 1
    else:
        st['ordinary'] += 1


def binom(n, r):
    if n < 0:
        return (-1)**r*comb(r-n-1, r)
    return comb(n, r)


def direct_coefficient(k, xs, selection, R):
    # Independent multivariate expansion by ordinary binomial coefficients.
    d = len(xs)
    zero = (0,)*d
    data = {zero:k.one()}
    for i, j in combinations(range(d), 2):
        n = dot(selection[i][0], selection[j][0])
        dx = xs[i]-xs[j]
        nxt = {}
        for alpha, c in data.items():
            for a in range(R-alpha[i]+1):
                for b in range(R-alpha[j]+1):
                    factor = k(binom(n, a+b)*comb(a+b, b)*(-1)**b)
                    if not factor: continue
                    beta = list(alpha)
                    beta[i] += a
                    beta[j] += b
                    beta = tuple(beta)
                    nxt[beta] = nxt.get(beta, k.zero())+c*factor*dx**(n-a-b)
        data = nxt
    return sum(c*prod([selection[i][1][r] for i, r in enumerate(alpha)])
               for alpha, c in data.items())


def confluence(k, xs, tables, R, st):
    p = int(k.characteristic())
    d = len(xs)
    H = max(dot(v, v) for A in tables for v, w in A)
    P = 1
    while P <= H+2*R: P *= p*p
    C = P if p == 2 else 2*P
    T = PolynomialRing(k, 't')
    t = T.gen()
    al = list(k)[:R+1]
    X = {(i, l):xs[i]+a*t for i in range(d) for l, a in enumerate(al)}
    V = matrix(k, [[a**h for a in al] for h in range(R+1)]).inverse()
    # weight below already includes one clearing factor t^R per slot
    W = {(i, l, b):sum(V[l, h]*c[h]*t**(R-h) for h in range(R+1))
         for i, A in enumerate(tables) for b, (v, c) in enumerate(A)
         for l in range(R+1)}
    full = T.zero()
    target = R*d
    components = Counter()
    for slots in combinations(X, d):
        for choices in product(*(range(len(tables[i])) for i, l in slots)):
            v = [tables[i][r][0] for (i, l), r in zip(slots, choices)]
            f = prod([W[i, l, r] for (i, l), r in zip(slots, choices)], T.one())
            for i, j in combinations(range(d), 2):
                f = (f*pow_series(X[slots[i]]-X[slots[j]], C+dot(v[i], v[j]), target+1)).truncate(target+1)
            full += f
            components[tuple(i for i, l in slots)] += f
            st['slot_terms'] += 1
    ref = k.zero()
    for selection in product(*tables):
        ref += direct_coefficient(k, xs, selection, R)
        st['coeffs'] += 1
    D = prod([(xs[i]-xs[j])**C for i, j in combinations(range(d), 2)], k.one())
    assert full == t**target*ref*D
    for groups, value in components.items():
        if len(set(groups)) < d:
            assert not value
            st['repeat'] += 1
    st['cases'] += 1
    st['nonzero'] += bool(ref)
    st['negative'] += any(dot(a, b) < 0 for i, j in combinations(range(d), 2)
                          for a, w in tables[i] for b, c in tables[j])


def main():
    set_random_seed(71923)
    st = Counter()
    for q in (8, 16, 32):
        k = GF(q, name='a')
        el = list(k)
        tables = [[((0, 0, 0, 0, 0), el[(2*i+3)%q]),
                   ((-1, i % 2, 0, 0, 0), el[2*i+1])] for i in range(3)]
        u = (1, 1, 1, 1, 0)
        w = (1, -1, -1, 1, 0)
        bad = (1, 1, 1, 0, 1)
        for m in (1, 2, 3):
            probes(k, el[:3], el[3:3+m], tables, [u, w, u][:m], el[2:2+m], st)
        probes(k, el[:3], el[3:5], tables, [u, w], el[2:4], st, P=4)
        probes(k, el[:3], el[3:5], tables, [u, bad], el[2:4], st, correction=True)
    for q in (8, 9, 16, 25):
        k = GF(q, name='a')
        el = list(k)
        for R in (1, 2, 3):
            for d in (2, 3, 4):
                v = (1, 0) if q % 2 == 0 else (1, 1)
                w = tuple(-a for a in v)
                A = [[(v, [el[(3*i+j*j+2)%q] for j in range(R+1)]),
                      (w, [el[(i+2*j+1)%q] for j in range(R+1)])] for i in range(d)]
                confluence(k, el[1:1+d], A, R, st)
    assert st['nonzero'] and st['negative'] == st['cases']
    print('Cauchy probe tests={ordinary}, Frobenius powers={power}, non-even counterexamples={counter}.'.format(**st))
    print('Fixed original choices={checks}, expanded non-discarded terms={terms}.'.format(**st))
    print('Confluence models={cases}, nonzero outputs={nonzero}, inputs with negative exponents={negative}.'.format(**st))
    print('Direct coefficients={coeffs}, slot choices={slot_terms}, vanishing repeated patterns={repeat}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
