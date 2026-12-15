"""Finite-ring tests of integer-moments.md, with independent polynomial division."""
from collections import Counter
from itertools import combinations
from sage.all import PolynomialRing, prod, set_random_seed
from test_elliptic_moments import small_ring


def run(p, P, count, mult, st):
    k, els, inv = small_ring(p, P)
    Q = p*p
    L = PolynomialRing(k, 'u')
    u = L.gen()
    T = u+u**p
    X = [x+p*(k(1)+n*k.gen()) for n,x in enumerate(els[:count])]
    def residue(x):
        f = x.lift()
        return int(f[0]) % p, int(f[1]) % p
    def trace_class(x):
        a,b = residue(T(x))
        assert b == 0
        return a
    def drop(f, n):
        assert not f.truncate(n)
        return L(f.list()[n:])
    def invert(f, prec):
        y = L(inv(f[0]))
        z = 1
        while z < prec:
            z *= 2
            y = (y*(2-f*y)).truncate(z)
        assert (y*f).truncate(prec) == 1
        return y.truncate(prec)
    pairs = list(combinations(range(count), 2))
    E = mult*len(pairs)
    U = mult*count
    base = (2*E-(p-1)*U)//(2*p)
    B = max(0, base-P)
    # Unnormalized polynomial. Trace is taken *after* multiplication by the label.
    lifted = [drop(T(x*u),1) for x in X]
    F = prod([lifted[j]-lifted[i] for i,j in pairs], L.one())**mult
    D = prod([u-t for t in els[1:]], L.one())**B
    # D has been made monic; the resulting constant factor is retained.
    G,rem = F.quo_rem(D)
    assert not rem and G.degree() <= Q*(U+P+1)
    assert G[0]*D[0] == prod([X[j]-X[i] for i,j in pairs], k.one())**mult
    st['norm'] += 1
    st['raised'] += (B>0)
    if B:
        over = prod([u-t for t in els[1:]], L.one())**base
        st['naive_fails'] += bool(F.quo_rem(over)[1])
    # A bounded selection of jets suffices to test the local formulas.
    for t in els[1:][:4]:
        colors = [trace_class(t*x) for x in X]
        Et = mult*sum(colors[i] == colors[j] for i,j in pairs)
        assert Et >= base
        J = min(2*(U+P+1)+1, 14)
        prec = J+B
        A = t+u
        W = []
        for x,c in zip(X,colors):
            r = T(x*A)-k(c)
            w = L.zero()
            for _ in range(prec+P+2):
                v = (r-w**p).truncate(prec)
                if v == w: break
                w = v
            assert T(w).truncate(prec) == r.truncate(prec)
            assert all(residue(a)==(0,0) for a in (w-x*u).list())
            if w[0]:
                assert w[0]**P == 0
                st['poles'] += 1
            if w != x*u:
                st['changed'] += 1
            W.append(w)
        internal = L.one()
        cross = L.one()
        corr = L.one()
        for i,j in pairs:
            a,b = W[j],W[i]
            if colors[i] == colors[j]:
                K = L.one()+sum((a**(p-1-l)*b**l).truncate(prec) for l in range(p))
                internal = (internal*(a-b)).truncate(prec)
                corr = (corr*K).truncate(prec)
            else:
                delta = k(colors[j]-colors[i])
                cross *= delta
                corr = (corr*(1+(T(a)-T(b))*inv(delta))).truncate(prec)
        # W is u*Y, so all negative powers of Y are kept here exactly.
        part = ((internal*cross*corr).truncate(prec)**mult).truncate(prec)
        part = (part*invert((A**E).truncate(prec),prec)).truncate(prec)
        assert part == F(A).truncate(prec)
        assert not part.truncate(max(0, Et-P+1))
        jet = (drop(part,B)*invert(drop(D(A).truncate(prec),B),J)).truncate(J)
        assert jet == G(A).truncate(J)
        st['jets'] += 1
        # The diagonal in the ordered pair product must be divided out.
        Y = W[:3]
        unord = L.one()
        diag = L.one()
        for a in Y:
            diag = (diag*(1+p*a**(p-1))).truncate(prec)
        for a,b in combinations(Y,2):
            K = 1+sum((a**(p-1-l)*b**l).truncate(prec) for l in range(p))
            unord = (unord*K).truncate(prec)
        ordered = L.one()
        for a in Y:
            for b in Y:
                K = 1+sum((a**(p-1-l)*b**l).truncate(prec) for l in range(p))
                ordered = (ordered*K).truncate(prec)
        fixed = (ordered*invert(diag,prec)).truncate(prec)
        assert fixed == (unord**2).truncate(prec)
        st['needed_diag'] += fixed != ordered


def main():
    set_random_seed(294420)
    st = Counter()
    for args in [(3,2,7,1), (3,3,8,2), (3,4,7,2), (5,2,8,1), (5,3,7,2)]:
        run(*args,st)
    assert min(st['needed_diag'],st['naive_fails'],st['poles']) > 0
    print('Prime-power normalizations={norm}, nonconstant common divisors={raised}, failures without the precision correction={naive_fails}.'.format(**st))
    print('Local identities={jets}, corrected coordinates={changed}, with nilpotent pole coefficient={poles}, nontrivial diagonal products={needed_diag}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
