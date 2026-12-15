"""Normalize the separable p-primary quotient using the first Miller coefficient."""
from functools import lru_cache
from math import prod
from sage.all import EllipticCurve,PolynomialRing,set_random_seed
from test_kernel_general import data,cases


def miller_slope(E,P,p):
    assert not P.is_zero() and (p*P).is_zero()
    def add(R,T):
        Q=R+T
        if Q.is_zero() or R.is_zero() or T.is_zero():return Q,E.base_ring()(0)
        if R==T:s=(3*R[0]**2+E.a4())/(2*R[1])
        else:s=(R[1]-T[1])/(R[0]-T[0])
        return Q,-s
    V=P
    c=E.base_ring()(0)
    for bit in bin(p)[3:]:
        V,t=add(V,V)
        c=2*c+t
        if bit=='1':
            V,t=add(V,P)
            c+=t
    assert V.is_zero() and c
    return c


def divpoly(X,A,B):
    # Odd division polynomials; for even k use psi_k/(2y).
    t=4*(X**3+A*X+B)
    @lru_cache(None)
    def v(k):
        if k==0:return X*0
        if k in (1,2):return X**0
        if k==3:return 3*X**4+6*A*X**2+12*B*X-A**2
        if k==4:return 2*(X**6+5*A*X**4+20*B*X**3-5*A**2*X**2-4*A*B*X-8*B**2-A**3)
        m=k//2
        if k%2==0:return v(m)*(v(m+2)*v(m-1)**2-v(m-2)*v(m+1)**2)
        L=v(m+2)*v(m)**3
        R=v(m-1)*v(m+1)**3
        return (L-t*t*R) if m%2 else (t*t*L-R)
    return v


def run(row):
    p=row[0]
    E,Q,M=data(row,False)
    F=E.base_ring()
    A,B=E.a4(),E.a6()
    P=(M//p)*Q
    c=miller_slope(E,P,p)
    assert all(miller_slope(E,i*P,p)==i*c for i in range(1,p))
    S=PolynomialRing(F,'X')
    X=S.gen()
    u=X**3+A*X+B
    assert (u**((p-1)//2))[p-1]==c**(p-1)
    h=1
    a=F.one()
    e=0
    while M%(p*h)==0:
        h*=p
        a=a**p*c**(p-1)
        e+=1
    root=lambda x:x**(p**((-e)%F.degree()))
    d=root(a)
    R=(M//h)*Q
    phi=E.isogeny(R)
    E0=EllipticCurve(F,[d**4*root(A),d**6*root(B)])
    assert E0==phi.codomain() and phi.scaling_factor()==1
    def value(T):
        V=h*T
        return E0(0) if V.is_zero() else E0(d*d*root(V[0]),d**3*root(V[1]))
    G=prod(X-(j*R)[0] for j in range(1,(h+1)//2))
    assert divpoly(X,A,B)(h)==a*G**h
    zeros=two=tally=0
    for x in F:
        v=root(divpoly(x,A,B)(h)/a)
        assert v==G(x)
        zeros+=int(v==0)
        two+=int(not u(x))
        if E.is_x_coord(x):
            T=E.lift_x(x)
            assert value(T)==phi(T) and value(-T)==phi(-T)
            tally+=1 if T==-T else 2
    assert tally+1==E.cardinality() and value(E(0))==phi(E(0))
    assert zeros==(h-1)//2
    print("p",p,"M",M,"p-part",h,"checks",p-1,len(F),zeros,two,tally+1,flush=True)
    return p-1,len(F),zeros,two,tally+1


if __name__=='__main__':
    set_random_seed(36489)
    checks=[run(row) for row in cases]
    print("additive, G, kernel, 2-torsion, map",tuple(map(sum,zip(*checks))))
    print("PASS")
