"""Fixed toy curves for short-endomorphism and cm-orders.

Independently construct quotient maps with Sage, compare on every rational
point, and test the homogeneous formula even when an affine denominator is 0.
"""
from math import isqrt, gcd
from functools import lru_cache
from sage.all import GF, EllipticCurve, set_random_seed
from test_periodic_probes import sequence


def candidates(E,l):
    if l==1:
        yield from E.automorphisms()
        return
    # For these fixed examples a generator of a suitable kernel is rational.
    for Q in E.points():
        if Q.order()!=l:continue
        iso = E.isogeny(Q)
        for u in iso.codomain().isomorphisms(E):
            yield u*iso


def choose(E,D,j):
    p=int(E.base_field().cardinality())
    t=p+1-int(E.cardinality())
    assert (4*p-t*t)%D==0
    v=isqrt((4*p-t*t)//D)
    assert D*v*v==4*p-t*t and t%p
    e = D%2+2*j
    l = (e*e+D)//4
    good = []
    for alpha in candidates(E,l):
        delta=alpha.scaling_factor()
        for w in (v,-v):
            a,b=(t-2-w*e)//2,-w
            if not (a-b*delta):continue
            if not all(a*T==alpha(b*T) for T in E.points()):continue
            if a-b*delta==-1:
                good.append((a,b,alpha,delta))
    assert good,(p,D,l)
    return good[0]


def run(p,A,B,D,j):
    F = GF(p)
    E=EllipticCurve(F,[A,B])
    a,b,alpha,delta = choose(E,D,j)
    if not a:
        assert all((abs(b)*alpha.degree())*T==E(0) for T in E.points())
        print("p",p,"D",D,"a=0, short annihilator",int(abs(b)*alpha.degree()))
        return 0,0,0
    assert a-b*delta==-1
    # z=x/y, so for a separable map with x-coordinate N/H the second
    # coordinate is y*(N/H)'/delta.
    g=alpha.x_rational_map()
    N,H=g.numerator(),g.denominator()
    U=delta*N*H
    V=N.derivative()*H-N*H.derivative()
    m=int(V.degree())
    assert U.degree()==m+1 and U.leading_coefficient()==delta*V.leading_coefficient()
    poles=0
    for R in E.points():
        if not R:continue
        if not R[1]*V(R[0]):poles+=1
        if not alpha(R):
            assert V(R[0])==0 or R[1]==0
            continue
        z=alpha(R)
        assert z[0]*R[1]*V(R[0])==z[1]*U(R[0])
    u=next(u for u in range(3) if (2*m+2+2*u)%p and (2*m+3+2*u)%p)
    k=2*m+2+2*u
    def hom(f,w,s,x):
        return sum(c*x**i*s**(2*(w-i)) for i,c in enumerate(f.list()))
    P=max(E.points(),key=lambda T:int(T.order()))
    r=int(P.order())
    assert r>2
    psi=sequence(A,B,int(P[0]),int(P[1]),p)
    def W(n):return F(psi(int(n)))
    @lru_cache(None)
    def xyz(i):
        s=W(i)
        x=P[0]*s**2-W(i+1)*W(i-1)
        y=(W(i+2)*W(i-1)**2-W(i+1)**2*W(i-2))/(2*W(2))
        assert y**2==x**3+A*x*s**4+B*s**6
        if i%r:
            R=i*P
            assert x==R[0]*s**2 and y==R[1]*s**3
        else:assert not s and x and y
        return s,x,y
    def C(h,i):
        if i%r:return W(h*i)/W(i)
        s,x,y=xyz(i)
        return h*(y/x)**(h*h-1)
    total=hits=0
    for i in range(-2*r,2*r+1):
        sa,xa,ya=xyz(a*i)
        sb,xb,yb=xyz(b*i)
        n=hom(U,m+1,sb,xb)*xb**u
        d=hom(V,m,sb,xb)*yb*xb**u
        val=C(a,i)*xa*d-C(b,i)*ya*n
        assert bool(val)==(i%r==0)
        if i%r==0:
            hits+=1
            s,x,y=xyz(i)
            assert val==V.leading_coefficient()*(a-b*delta)*(y/x)**(3*a*a+(k+1)*b*b-1)
        total+=1
    print("p",p,"D",D,"degree",int(alpha.degree()),"N",int(E.cardinality()),
          "a,b",a,b,"ord",r,"weights",k,k+1,"poles",poles,"indices",total)
    return total,hits,poles


if __name__=='__main__':
    set_random_seed(9235)
    cases=[(13,1,0,4,0),(17,2,0,4,0),(101,1,0,4,0),(109,3,0,4,0),
           (7,0,1,3,0),(13,0,3,3,0),(31,0,2,3,0),(103,0,7,3,0),
           (59,13,27,11,0),(71,45,16,11,0),(113,73,111,11,0),
           (131,39,108,8,1),(137,31,28,7,0),(137,65,70,8,1),
           (163,55,89,8,0),(179,117,62,7,0)]
    results=[run(*case) for case in cases]
    total,hits,poles=map(sum,zip(*results))
    assert total>1000 and poles>0
    print("curves",len(results),"indices",total,"hits",hits,"poles",poles)
    print("PASS")
