"""Exact, fixed, reduced-size checks of the odd-characteristic circle identities.

The small test isogeny is pi-1 itself. Its kernel is cyclic of size m.
We independently compare the projected line with powers of linear factors
in the degree-m Lang fiber. No elliptic or field logarithm is used.
"""
from sage.all import GF, EllipticCurve, PolynomialRing, matrix, vector, ZZ, set_random_seed


def affine(t):
    return (0, 1) if t is None else (1, t)


def project(a, b):
    assert a or b
    return b/a if a else None


def tensor(x, y):
    return [a*b for a in x for b in y]


def pelline(B, U):
    """Line in the pencil through B at U, including ramified fibers."""
    if not B:
        return U[0] if U else None
    if not U or (U != B and U[0] == B[0]):
        return None
    if U == B:
        a = B.curve().a_invariants()
        return (3*B[0]**2+2*a[1]*B[0]+a[3])/(2*B[1]) if B[1] else None
    return (U[1]-B[1])/(U[0]-B[0])


def lift_map(K, boundary):
    # Each row is a pair of corresponding projective points in dimension 3.
    eqs = []
    for X, Y in boundary:
        i = next(i for i in range(4) if Y[i])
        for j in range(4):
            if i != j:
                row = [K.zero()]*16
                for t in range(4):
                    row[4*j+t] = X[t]*Y[i]
                    row[4*i+t] = -X[t]*Y[j]
                eqs.append(row)
    ker = matrix(K,eqs).right_kernel()
    assert ker.dimension()==1
    F = matrix(K,4,4,ker.basis()[0].list())
    assert F.det()
    return F


def one_case(q, m, ell, coeffs, mark):
    k = GF(q, name='u')
    K = k.extension(2, 'v')
    C = [k(a) for a in coeffs(k.gen())]
    E = EllipticCurve(K, C)
    H = E(0)
    R = E(*[K(x) for x in mark(k.gen())])
    assert R.order() == m
    def pi(V):
        return E(V[0]**q,V[1]**q) if V else H
    sig = lambda V: -pi(V)
    Gamma = list(E.points())
    assert len(Gamma) == m*(2*(q+1)-m)
    T = [V for V in Gamma if sig(V)==V]
    assert len(T)%8==4 and len(T)==2*(q+1)-m
    doubles = {2*V for V in T}
    b = next(V for V in T if V not in doubles and V.order() == len(T))
    assert 2*b
    T0 = sorted({4*V for V in T})
    reps = [V for V in T0 if V and V < -V]
    assert len(reps)>=2
    iota = {i*R:i for i in range(m)}
    N = [V for V in Gamma if V+sig(V)==b]
    assert len(N)==m
    om = N[0]
    cb = om-sig(om)
    f = lambda V: pelline(cb-R,V-om)
    g = lambda V: pelline(cb-R,V-om+R)
    v = lambda V: pelline(-b,V)
    D = list(dict.fromkeys(v(V) for V in T+N))
    rho = q+1
    assert len(D)==rho
    did = {x:i for i,x in enumerate(D)}
    special = {did[v(V)]*rho+did[v(V-R)]:V for V in N}
    assert len(special)==m
    boundary = {f(V):V for V in T}
    assert len(boundary)==len(T)
    assert all(g(V)==(f(V)**q if f(V) is not None else None) for V in T)
    grid = list(K)+[None]
    def quad(X):
        return tensor(affine(X),affine(X**q if X is not None else None))
    def ortho(X):
        a,c = affine(X)
        return (-c,a)
    def ranks(V,r):
        return tensor(ortho(v(V+r)),ortho(v(V-r)))
    W = [rho if t in special else 1 for t in range(rho*rho)]
    Ms = []
    for r in reps:
        F = lift_map(K,[(quad(f(V)),ranks(V,r)) for V in T])
        # Verify the same lift at all degree-two points, off the rational grid.
        for V in Gamma:
            lhs = F*vector(K,tensor(affine(f(V)),affine(g(V))))
            rhs = vector(K,ranks(V,r))
            j = next(i for i,h in enumerate(rhs) if h)
            assert rhs[j]*lhs == lhs[j]*rhs
        M = matrix(ZZ,rho*rho,len(grid))
        for col, X in enumerate(grid):
            if X in boundary:
                V = boundary[X]
                i, j = did[v(V+r)],did[v(V-r)]
                for t in range(rho):
                    M[rho*i+t,col] += 1
                    M[rho*t+j,col] += 1
                M[rho*i+j,col] -= rho
            else:
                a,c,d,e = F*vector(K,quad(X))
                assert a*e != c*d
                for i,t in enumerate(D):
                    z,w = affine(t)
                    j = did[project(c*z+e*w,-a*z-d*w)]
                    M[rho*i+j,col] = rho
        for row,V in special.items():
            assert M.row(row).support()==[grid.index(f(V-r))]
        Ms.append(M)
    # Integers, not reduced modulo the field characteristic. All columns
    # have been multiplied by rho to remove denominators.
    from sage.all import diagonal_matrix
    diagW = diagonal_matrix(ZZ,W,sparse=False)
    products = 0
    for i,U in enumerate(Ms):
        for V in Ms[:i]:
            Huv = U.transpose()*(diagW*V)
            assert Huv == Huv.transpose()
            assert not (U.transpose()*V).is_symmetric()
            products += 1
    # The two precisions in the comparison proof.
    assert ell>2*q and pow(q,m//2,ell)==1 and pow(q,m//2,ell**2)!=1
    u = int(GF(ell)(q).sqrt(extend=False))
    assert pow(u,m,ell)==1
    ell2 = ell**2
    uh = (u-(pow(u,m,ell2)-1)*pow(m*pow(u,m-1,ell2),-1,ell2))%ell2
    assert pow(uh,m,ell2)==1
    z = uh**2 % ell2
    h = [0]*rho
    for V in N:
        h[did[v(V)]] += pow(uh,-iota[V-sig(V)],ell2)
    assert sum(h)%ell2==0 and (sum(a*a for a in h)-m)%ell2==0
    Wpsi = vector(ZZ,[(a+c)%ell2 for a in h for c in h])
    psi = vector(ZZ,[int(a)*pow(w,-1,ell2)%ell2 for a,w in zip(Wpsi,W)])
    assert all(all(a%ell2==0 for a in M.transpose()*Wpsi) for M in Ms)
    val = int(psi*Wpsi)%ell2
    assert val==2*m*pow(rho,-1,ell2)*(q-z)*(q-pow(z,-1,ell2))%ell2
    assert val and val%ell==0
    # Projection of the full smaller system to one copy of each sign pair.
    F = GF(ell)
    A = matrix(F,0,len(grid)+len(reps))
    for i,M in enumerate(Ms):
        U = matrix(F,len(W),len(reps))
        U.set_column(i,vector(F,rho*psi))
        A = A.stack(matrix(F,M).augment(-U))
    kernel = A.right_kernel_matrix()
    projection = kernel[:,len(grid):].row_space()
    assert projection.dimension()==1
    sc = list(map(int,projection.basis()[0]))
    # pi-1 is the quotient map, pi(P)-P=R. Its x-coordinate is
    # independent of the sign of P, and all m roots have degree m.
    B = PolynomialRing(k,'X')
    X = B.gen()
    poly = X**3+C[1]*X**2+C[3]*X+C[4]
    delta = (X**q-X)**2
    num = poly**q+poly+2*poly**((q+1)//2)-(C[1]+X**q+X)*delta
    minpoly = ((num-k(R[0])*delta)//num.gcd(delta)).monic()
    assert minpoly.degree()==m and minpoly.is_irreducible()
    J = k.extension(minpoly, 'w')
    alpha = J.gen()
    # The point U=-r in the twist satisfies (pi-1)U=2r.
    table = [(alpha-k(V[0]))**((q**m-1)//ell) for V in reps]
    assert len(set(table))>1
    assert len(set(sc))>1
    for i in range(len(sc)):
        for j in range(i):
            assert (table[i]/table[0])**(sc[j]-sc[0]) == (table[j]/table[0])**(sc[i]-sc[0])
    print('q=%d m=%d ell=%d twist=%d b-order=%d rows=%d columns=%d Gram-pairs=%d projected-rank=1 ratios=OK' %
          (q,m,ell,len(T),b.order(),A.nrows(),A.ncols(),products),flush=True)


if __name__=="__main__":
    set_random_seed(69071)
    one_case(19,12,127,lambda t:[0,0,0,1,2],lambda t:(14,9))
    one_case(23,20,292561,lambda t:[0,0,0,1,9],lambda t:(0,3))
    one_case(27,20,61,lambda t:[0,2,0,0,t],lambda t:(t+1,t**2+2*t))
    print("PASS")
