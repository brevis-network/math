"""Small checks for the Frobenius-graph interpolation argument.

All sample sets come from fourth multiples on fixed small curves. The
arithmetic here checks two interpolation systems on an already known
power table. The case s=81 satisfies the graph and centering bounds themselves.
The cases do not impose the auxiliary curve construction parameters. No arbitrary inputs are accepted.
"""
from sage.all import GF, EllipticCurve, PolynomialRing, matrix, prod, set_random_seed


def sample(s, i):
    k = GF(s*s, name='u')
    a = k.gen()
    E = EllipticCurve(k,[0,1,0,a,a**i])
    n = int(E.cardinality())
    assert n%8 == 4
    Z = set()
    for x0 in k:
        v = x0**3+x0**2+a*x0+a**i
        if not v.is_square():
            continue
        x = x0
        for _ in range(2):
            y2 = x**3+x**2+a*x+a**i
            if not y2:
                x = None
                break
            x = (3*x**2+2*x+a)**2/(4*y2)-1-2*x
        if x is not None:
            Z.add(x)
    assert len(Z)==(n//4-1)//2
    return k,n,sorted(Z,key=lambda z:z.to_integer())


def orders(F, roots):
    X = F.parent().gen()
    result = []
    for a in roots:
        f = F
        v = 0
        while not f(a):
            f = f//(X-a)
            v += 1
        result.append(v)
    return result


def interpolation(s, d, n, J, M, Rinv):
    # A(z) = R(z)^(-1) D(z^s). Ordered columns give minimal deg D.
    low = d*s
    assert n > 2*low
    L = [Rinv]
    for _ in range(low):
        L.append((L[-1] << s) % M)
    rows = matrix(J, [[f[j] for j in range(low+1,n)] for f in L])
    # Echelonize D_1,...,D_low, then the constant column.
    tab = rows[1:].stack(rows[0:1]).transpose().echelon_form()
    a = [J(1)]+[J.zero()]*low
    for i,j in enumerate(tab.pivots()):
        assert j<low
        a[1+j] = -tab[i,low]
    D = M.parent()(a)
    A = sum((c*f for c,f in zip(a,L) if c),M.parent().zero())
    assert D(0)==1 and A and A.degree()<=low
    return D,A,low+1-len(tab.pivots())


def run(s, i, d, digits):
    k,n,Z = sample(s,i)
    q = s*s
    N = q**d-1
    assert len(digits)==2*d
    exponent = sum(x*s**b for b,x in enumerate(digits))
    assert 0 <= exponent < N
    J = GF(q**d,name='b')
    alpha = J.gen()
    assert alpha**q != alpha
    rho = min(k.modulus().change_ring(J).roots(multiplicities=False),key=lambda a:a.to_integer())
    T = [z.polynomial().change_ring(J)(rho) for z in Z]
    B = PolynomialRing(J,'X')
    X = B.gen()
    M = prod(X-z for z in T)
    roots = [-1/alpha**(q**j) for j in range(d)]
    rs = [z**s for z in roots]
    # The examples have d=2. Check directly that no root is a branch
    # value of x on the indicated curve or its s-power conjugate.
    assert all(z**3+z**2+rho*z+rho**i for z in roots)
    assert all(z**3+z**2+rho**s*z+rho**(i*s) for z in rs)
    lam = alpha**19
    Rinv = power_mod_poly(1+alpha*X,N-exponent,M)/lam
    assert all(Rinv(z)*lam*(1+alpha*z)**exponent==1 for z in T)
    D,A,w1 = interpolation(s,d,len(T),J,M,Rinv)
    nu, mu = orders(D,rs),orders(A,roots)
    a = 4*(4*d+1)
    chi = n-2*a*(s+1)+a*a
    if s==81:
        assert chi>0 and a+2 < s//2
        assert all((nu[j]-digits[2*j+1])%s<=a for j in range(d))
        assert all((mu[j]+digits[2*j]+1)%s<=a for j in range(d))
    shift = 0
    c = s//2
    for j in range(d):
        shift += q**j*(s*((c-nu[j])%s)+(c+mu[j]+1)%s)
    target = (exponent+shift)%N
    Rinv2 = Rinv*power_mod_poly(1+alpha*X,N-shift,M)%M
    D2,A2,w2 = interpolation(s,d,len(T),J,M,Rinv2)
    nu2,mu2 = orders(D2,rs),orders(A2,roots)
    h = [z-1 for z in nu2]
    l = [s-z for z in mu2]
    assert all(0<=t<s for t in h+l)
    decoded = sum(q**j*(s*h[j]+l[j]) for j in range(d))
    assert decoded == target and (decoded-shift)%N == exponent
    assert all(D2(z**s)==A2(z)*lam*(1+alpha*z)**target for z in T)
    print("s=%d d=%d curve-points=%d selected=%d dimensions=%d,%d graph-chi=%d shifted-wrap=%d recovery=OK" %
          (s,d,n,len(T),w1,w2,chi,exponent+shift>=N),flush=True)


def power_mod_poly(f,e,M):
    g = M.parent().one()
    while e:
        if e & 1:
            g = g*f%M
        f = f*f%M
        e //= 2
    return g


if __name__ == '__main__':
    set_random_seed(9078)
    run(49,11,2,[48,47,2,48])
    run(81,10,2,[1,80,4,0])
    print("PASS")
