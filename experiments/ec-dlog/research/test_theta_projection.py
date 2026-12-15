"""Projection to a kernel divisor.  Only fixed small curves are used.

Two computations of the same coefficient are compared. The first uses
the local formulas on H. The second evaluates quotients of rational functions
on two other cosets and has no tangent arithmetic.
"""
from functools import lru_cache, reduce
from itertools import product
from operator import xor
from math import gcd, prod
from sage.all import GF, EllipticCurve, PolynomialRing, set_random_seed
from test_periodic_probes import sequence


def divs(x,y,A,B):
    @lru_cache(None)
    def f(i):
        if i==0:return 0
        if i==1:return 1
        if i==2:return 2*y
        if i==3:return 3*x**4+6*A*x**2+12*B*x-A**2
        if i==4:return 4*y*(x**6+5*A*x**4+20*B*x**3-5*A**2*x**2-4*A*B*x-8*B**2-A**3)
        k = i//2
        if i%2:return f(k+2)*f(k)**3-f(k-1)*f(k+1)**3
        return f(k)*(f(k+2)*f(k-1)**2-f(k-2)*f(k+1)**2)/(2*y)
    return f


def half(k,F):
    return F(k)/2


def run(data,b):
    p,A,B,x,y,M = data
    assert sum(z*z for z in b)==M and gcd(*b)==1 and gcd(M,p*(p-1))==1
    K = GF(p)
    h = PolynomialRing(K,'X')
    X = h.gen()
    f = X**3+A*X+B
    deg = max(g.degree() for g,m in f.factor())
    F = GF(p**(2*deg),'u')
    E = EllipticCurve(F,[A,B])
    P = E(x,y)
    assert P.order()==M
    roots = sorted(f.change_ring(F).roots(multiplicities=False),key=str)
    assert len(roots)==3
    labels = [None]+roots
    H = [j*P for j in range(M)]
    W = sequence(A,B,x,y,p)
    c = F(pow(W(p-1)*pow(W(p-1+M),-1,p),pow(M*M,-1,p-1),p))
    a = [c**(j*j)*W(j) for j in range(M)]
    z = [F.zero(),F.zero()]
    for j in range(1,M-1):
        slope = ((3*F(x)**2+A)/(2*F(y)) if j==1 else
                 (H[j][1]-y)/(H[j][0]-x))
        z.append(z[-1]-slope)
    z = [v-j*z[-1]/M for j,v in enumerate(z)]
    assert all(z[j]==-z[-j] for j in range(M))
    R = PolynomialRing(F,'e')
    L = R.quotient(R.gen()**2,'t')
    e = L.gen()
    l = M+1 if (M+1)%p else 2*M+1
    for j in range(1,M):
        X0,Y = H[j][0],H[j][1]
        val = divs(X0-2*Y*e,Y-(3*X0**2+A)*e,A,B)(l).lift()
        assert val[1]==z[j]*val[0]*l*(1-l)
    def J(j,v):
        t = j%M
        if t==0:return L(v)*e
        return L(a[t])*(1+v*z[t]*e)
    def coord(j,v,r):
        return (P[0]-r)*J(j,v)**2-J(j+1,v)*J(j-1,v)/c**2
    def item(j,i,u):
        if u==0:return J(2*i*j,F(i))
        r = labels[u]
        w = half(i,F)
        t = coord(i*j,w,r)**2-(3*r**2+A)*J(i*j,w)**4
        if (i*j)%M==0:assert t==1
        else:
            S = H[2*i*j%M]
            assert t**2==(S[0]-r-2*i*S[1]*e)*J(2*i*j,F(i))**2
        return t
    tab = {(j,i,u):item(j,i,u) for i in set(b) for j in range(M) for u in range(4)}
    def outside():
        out = []
        for X0 in (F.gen()+i+F.gen()**2*j for j in range(p) for i in range(p)):
            if not E.is_x_coord(X0):continue
            S = E.lift_x(X0)
            if (2*S) in H:continue
            if any(2*(T-S) in H for T in out):continue
            out.append(S)
            if len(out)==2:return out
        raise AssertionError("missing test coset")
    def sample(S):
        x,y = S[0],S[1]
        psi = divs(x,y,A,B)
        den = psi(2)**M*prod((2*S)[0]-H[i][0] for i in range(1,(M+1)//2))
        assert den
        vals = {}
        for i in set(b):
            vals[i,0] = psi(2*i)
            for u in range(1,4):
                P2 = psi(i)**2
                v = (x-labels[u])*P2-psi(i+1)*psi(i-1)
                vals[i,u] = v**2-(3*labels[u]**2+A)*P2**2
        return vals,1/den
    tests = [[sample(S+T) for T in H] for S in outside()]
    tried = ok = 0
    first = None
    for U in product(range(4),repeat=len(b)):
        if reduce(xor,(u for i,u in zip(b,U) if i%2),0):continue
        tried += 1
        ff = [prod(tab[j,i,u] for i,u in zip(b,U)) for j in range(M)]
        v = sum(ff).lift()
        assert v[0]==0
        for test in tests:
            assert sum(w*prod(T[i,u] for i,u in zip(b,U)) for T,w in test)==v[1]
        if first is None:first=int(v[1])
        if v[1]:ok += 1
    assert ok and tried==4**(len(b)-1)
    print("p",p,"M",M,"b",b,"degree",deg,"choices",tried,
          "nonzero",ok,"unshifted",first)
    return tried,ok,M-1


if __name__=='__main__':
    set_random_seed(81409)
    cases = [
        ((113,3,6,39,2,5),(1,2)),((41,0,1,7,4,7),(1,1,1,2)),
        ((31,2,25,0,5,37),(1,6)),((31,2,25,0,5,37),(1,2,4,4)),
        ((31,2,25,0,5,37),(1,1,1,3,5)),((43,1,9,0,3,19),(1,3,3)),
        ((53,1,1,0,1,29),(2,3,4)),((53,1,1,0,1,29),(1,1,1,1,5)),
        ((59,2,25,0,5,61),(3,4,6)),((67,1,25,0,5,41),(4,5)),
        ((59,0,1,3,21,15),(1,1,2,3)),((41,0,1,1,17,21),(1,2,4)),
        ((23,1,12,5,2,15),(1,1,2,3))]
    sizes = [run(*case) for case in cases]
    t,o,d = map(sum,zip(*sizes))
    print("total",t,"nonzero",o,"rational comparisons",2*t,"log derivatives",d)
    print("PASS")
