"""Check the auxiliary Artin-Schreier curve on fixed small examples.

The only inputs are the cases below.  Generation is certified by Weil
pairings on a *subset* of the constructed points.  No logarithms are used.
Run with sage -python research/test_supersingular.py.
"""
from itertools import combinations
from sage.all import GF, EllipticCurve, PolynomialRing, ZZ, matrix, vector, lcm

B = GF(2)
R = PolynomialRing(B, 'X')
X = R.gen()


def run(s, d, ann):
    degree = s*d
    q = 2**s
    K = GF(2**degree, name='a', modulus='minimal_weight')
    basis = [K.gen()**i for i in range(degree)]
    V = lambda x: vector(B, x._vector_())
    from_bits = lambda v: sum((a for x, a in zip(v, basis) if x), K(0))
    def op(f):
        return matrix(B, [V(f(a)) for a in basis]).transpose()
    sigma = lambda x: x**q
    AS = lambda x: x*x+x
    S = op(lambda x: sigma(x) + x)
    T = op(AS)
    kb = [from_bits(v) for v in S.right_kernel().basis()]
    assert len(kb) == s
    A = ZZ(2**(degree//2)-(-1)**(degree//2))
    E = EllipticCurve(K, [0,0,1,0,0])
    E.set_order(A*A, check=False)
    _, rem = (X**d+1).quo_rem(ann)
    assert not rem
    def apply(poly, x):
        v = K.zero()
        for bit in reversed(poly.list()):
            v = sigma(v) + (x if bit else K.zero())
        return v
    # A fixed basis can fail to hit a generator of a module with
    # more than one primary part. Construct the parts separately.
    alpha0 = K(0)
    for f, a in ann.factor():
        pr = (X**d+1)//(f**a)
        u = next(apply(pr,x) for x in basis if apply((f**(a-1))*pr,x))
        alpha0 += u
    assert not apply(ann,alpha0)
    def orbit(x):
        res = []
        for _ in range(d):
            res.append(x)
            x = sigma(x)
        assert x == res[0]
        return res
    assert len(set(orbit(alpha0))) == d
    def sqrt(x):
        return x**(2**(degree-1))
    def small(j):
        return sum((x for i,x in enumerate(kb) if (j >> i)&1), K.zero())
    for j in range(1,q):
        alpha = alpha0*small(j)
        beta = alpha**2 + sqrt(alpha)
        if len(set(orbit(beta))) < d or (alpha**3).trace():
            continue
        c = from_bits(T.solve_right(V(alpha**3)))
        break
    else:
        raise AssertionError("missing scalar")
    assert AS(c) == alpha**3
    betas = orbit(beta)
    W = matrix(B,[V(x) for x in betas]).row_space()
    r = W.dimension()
    assert r <= ann.degree() and s >= 2*r+6
    Z = PolynomialRing(K, 't')
    t = Z.gen()
    U = Z.one()
    for v in W:
        U *= t+from_bits(v)
    U2 = t
    for v in W.basis():
        U2 = U2**2 + U2(from_bits(v))*U2
    assert U == U2
    assert all((j & (j-1)) == 0 and j > 0 for j in U.dict())
    coeff = [U[2**(r-i)] for i in range(r+1)]
    for i in range(r+1):
        for _ in range(r-i):
            coeff[i] = sqrt(coeff[i])
    assert all(sigma(x) == x for x in coeff) and coeff[0] == 1
    L = sum(a*t**(2**i) for i,a in enumerate(coeff))
    assert L.derivative() == 1 and L.degree() == 2**r
    def correction(b):
        z = Z.zero()
        h = K.zero()
        for i in range(r):
            h = b*coeff[i]+h**2
            z += h*t**(2**i)
        assert z**2+z == b*L
        return z
    D = correction(beta)
    # Distinct conjugates give distinct nontrivial sign characters
    # on the geometric kernel. Nonzero reduced polynomial degree < |ker L|.
    corrs = [correction(b) for b in betas]
    assert all(0 < (x+y).degree() < L.degree() for x,y in combinations(corrs,2))
    # The map C -> E holds identically in the polynomial ring.
    shift = sqrt(alpha)*L + c + D
    assert L**3+shift**2+shift == (alpha+L)**3
    M = T.stack(S)
    zero = V(K(0))
    # Only take early points of the prescribed k-curve. The lcm
    # certificate implies surjectivity of the generated subgroup.
    points = []
    m = ZZ(1)
    for j in range(min(100,q)):
        z = small(j)
        w = L(z)**3
        try:
            y = from_bits(M.solve_right(V(w).concatenate(zero)))
        except ValueError:
            continue
        assert sigma(y) == y and AS(y) == w
        P = E(alpha+L(z),y+shift(z))
        assert A*P == E(0)
        for Q in points:
            pair = P.weil_pairing(Q, A, algorithm='sage')
            h = pair.multiplicative_order()
            assert A%h == 0 and pair**h == 1
            m = lcm(m,h)
            if m == A:
                break
        points.append(P)
        if m == A:
            break
    assert m == A, (s,d,r,m,A)
    print('s=%2d d=%2d rank=%d genus=%2d points=%d pairing lcm=%s' %
          (s,d,r,2**r,len(points),str(A)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    for case in [
        (10,3,X**2+X+1), (14,5,X**4+X**3+X**2+X+1),
        (12,7,X**3+X+1), (18,9,X**6+X**3+1),
        (14,15,X**4+X+1), (14,4,(X+1)**3),
        (14,6,(X+1)**2*(X**2+X+1)),
    ]:
        run(*case)
    print('PASS')
