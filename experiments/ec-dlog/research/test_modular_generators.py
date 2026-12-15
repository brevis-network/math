"""Fixed algebraic tests for the marked isogeny maps. No input is read.

These small tests do not meet the conservative genus versus field-size
bound in the proof. They test the exact equations, the descent and the
pairing certificates for these specific fibers. No logarithms are used.
Run with sage -python research/test_modular_generators.py.
"""
from sage.all import GF, EllipticCurve, ZZ, lcm, set_random_seed, PolynomialRing
from itertools import combinations

set_random_seed(42170)


def check_cusps():
    R = PolynomialRing(GF(2),'u')
    u = R.gen()
    A = PolynomialRing(R,'v')
    v = A.gen()
    F = v*v+v+u**3+u**2
    C = v*(u+v)
    B = C*(v+1)
    D = B**3*C*((u+C)**3+(v+1)*u**3)
    N = u**24*(u+1)**22*(u**5+u**3+1)
    assert (D*D(v+1)-N) % F == 0
    # Compute the two jets at u=1 in F2[t]/t^12.
    for c in [0,1]:
        x = R(1)+u
        y = R(c)
        for _ in range(5):
            y = (y**2+x**3+x**2)%u**12
        assert (y*y+y+x**3+x**2)%u**12 == 0
        assert sum(coef(x)*y**i for i,coef in enumerate(D.list()))%u**12 == u**11
    assert (u**5+u**3+1).is_squarefree()
    print('Checked the discriminant norm and jets, 5 poles of order 11 and 5 simple poles.')


def normalize(E, T):
    x, y = T[0], T[1]
    a1, a2, a3, a4, _ = E.a_invariants()
    A3 = a3+a1*x
    slope = (x*x+a4+a1*y)/A3
    A2 = a2+x+slope*slope+a1*slope
    scale = A3/A2
    b = A2/scale**2
    c = 1+a1/scale
    r = b/c
    w = c/(r+1)
    v = r+1
    u = v/(w+1)
    assert v**2+v == u**3+u**2
    assert b**3*c*((1+c)**3+r) == E.discriminant()/scale**12
    return u, v


def run(s, ell, m, labels):
    q = 2**s
    k = GF(q, 'a', modulus='minimal_weight')
    L = GF(2**(s*(ell-1)), 'z', modulus='minimal_weight')
    a = min(k.modulus().change_ring(L).roots(multiplicities=False),
            key=lambda t: t.to_integer())
    embed = lambda t: k.from_integer(t).polynomial().change_ring(L)(a)
    sigma = lambda E,P: E(P[0]**q, P[1]**q)
    B = EllipticCurve(L, [0,1,1,0,0])
    assert s*m%4 == 0 and (ell-1)%(2*m) == 0
    # On B/F_2, fourth Frobenius is [-4].
    A = ZZ(abs((-4)**(s*m//4)-1))
    F = GF(ell)
    zs = [z for z in F if z and z.multiplicative_order() == 2*m]
    images = []
    long_count = 0
    for left, right in labels:
        u, v = embed(left), embed(right)
        assert B(u,v)
        r = v+1
        w = 1+v/u
        c = w*v
        b = r*c
        D = EllipticCurve(L,[1+c,b,b,0,0])
        T = D(0,0)
        assert 11*T == D(0) and normalize(D,T) == (u,v)
        assert [(i*T)[0] for i in range(2,7)] == [
            b, c, r*(r+1), r*w*(w+1), w*(r+1)*(r+w)/(w+1)**2]
        roots = D.division_polynomial(ell).roots(multiplicities=False)
        assert len(roots) == (ell*ell-1)//2
        eig = {}
        for x in roots:
            P = D.lift_x(x)
            assert ell*P == D(0)
            Pq = sigma(D,P)
            for z in zs:
                k1 = F(2)**(s//2)*z
                if ZZ(k1)*P == Pq:
                    eig[k1] = P
        assert len(eig) == 2
        h, j = sorted(eig, key=int)
        assert h*j == F(q)
        step = j/h
        assert step.multiplicative_order() == m
        U, V = eig[h], eig[j]

        def marked(P):
            assert P and ell*P == D(0)
            P.set_order(ell)
            phi = D.isogeny(P, algorithm='velu')
            R = phi(T)
            assert phi.degree() == ell and 11*R == phi.codomain()(0)
            J = B(*normalize(phi.codomain(),R))
            assert A*J == B(0)
            return J

        points = {i:marked(U+ZZ(i)*V) for i in F}
        infinity = marked(V)
        assert sigma(B,infinity) == infinity
        for i in F:
            assert sigma(B,points[i]) == points[step*i]
            P = points[i]
            if all(B(P[0]**(q**t),P[1]**(q**t)) != P for t in range(1,m)):
                long_count += 1
        images += list(points.values()) + [infinity]
    assert long_count > 0
    multiple = ZZ(1)
    for R, S in combinations(images,2):
        if R == S or R == -S:
            continue
        e = R.weil_pairing(S, A, algorithm='sage')
        order = A
        for p in A.prime_divisors():
            while order%p == 0 and e**(order//p) == 1:
                order //= p
        assert e**order == 1
        multiple = lcm(multiple,order)
        if multiple == A:
            break
    assert multiple == A
    print(f's={s:2d} ell={ell:2d} m={m} images={len(images):2d} orbit-length-m={long_count:2d}'
          f' A={A} pairing-lcm={multiple} leftover={A//multiple}', flush=True)
    return A, multiple


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    check_cusps()
    for case in [
        (4, 5, 2, [(6,2),(6,3)]),
        (8, 5, 2, [(2,174),(3,173)]),
        (12, 7, 3, [(7,414),(34,1797)]),
        (12, 13, 3, [(2,3610),(54,1715)]),
        (12, 17, 4, [(2,3611),(7,415)]),
        (12, 13, 6, [(2,3611),(26,1225)]),
    ]:
        run(*case)
    print('PASS')
