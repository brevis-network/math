"""Recover a small endomorphism in the origin chart, even in small p.

No torsion points or polynomial factorization enter reconstruction. Compare
the answer with an isogeny from the Sage kernel list on tiny examples.
"""
from math import isqrt
from sage.all import (EllipticCurve,GF,PowerSeriesRing,PolynomialRing,
                      matrix,vector,set_random_seed)


def jets(E,L):
    A,B=E.a4(),E.a6()
    R=PowerSeriesRing(E.base_field(),'z',default_prec=L)
    t=R.gen().add_bigoh(L)
    zero=R(0).add_bigoh(L)
    def u(z):
        x=zero
        for i in range(1,L+1):
            y=z**3+A*z*x*x+B*x**3
            if y==x:return x
            x=y
        raise AssertionError("failed local expansion")
    def add(z,w):
        x,y=u(z),u(w)
        a=(z**2+z*w+w**2+A*x**2)/(1-A*w*(x+y)-B*(x*x+x*y+y*y))
        c=x-a*z
        assert y==a*w+c
        return (z+w+c*(2*A*a+3*B*a*a)/(1+A*a*a+B*a**3)).add_bigoh(L)
    def mul(n,z):
        if n<0:return mul(-n,-z)
        w=zero
        while n:
            if n%2:w=add(w,z)
            z=add(z,z)
            n//=2
        return w
    return t,u,add,mul


def reconstruct(E,v,T,L0):
    K=E.base_field()
    q=int(K.cardinality())
    l=int(L0)
    tr=q+1-int(E.cardinality())
    a=(tr-v*T)//2
    assert tr==2*a+v*T and (a*a+a*v*T+v*v*l)==q
    assert K(v) and K(a) and K(l)
    delta=-K(a)/K(v)
    L=4*l+8
    t,u,add,mul=jets(E,L)
    target=add(t**q,mul(-a,t))
    p=int(K.characteristic())
    modulus=p
    while modulus<L:modulus*=p
    z=mul(pow(v,-1,modulus),target)
    assert z[1]==delta and mul(v,z)==target
    s=u(t)/t
    v0=u(z)/z
    basis=[s**i for i in range(l+1)]
    columns=basis+[-f*v0 for f in basis[1:]]
    mat=matrix(K,[[f[j] for f in columns] for j in range(4*l+1)])
    rhs=vector(K,[v0[j] for j in range(4*l+1)])
    try:c=mat.solve_right(rhs)
    except ValueError:return None
    R=PolynomialRing(K,'x')
    x=R.gen()
    n=R(list(c[:l+1]))
    d=R([1]+list(c[l+1:]))
    if not n or n[0] or n[1]!=delta**2:return None
    f=d(1/x)/n(1/x)
    if max(f.numerator().degree(),f.denominator().degree())!=l or f==x:return None
    g=f.derivative()/delta
    if (x**3+E.a4()*x+E.a6())*g**2!=f**3+E.a4()*f+E.a6():return None
    m=(x**3+E.a4()*x+E.a6())*(g+1)**2/(f-x)**2-f-x
    if max(m.numerator().degree(),m.denominator().degree())!=1+l-T:return None
    return a,f,g,delta


def run(p,m,A,B,D,j,allowed=True):
    K=GF(p**m,'c')
    E=EllipticCurve(K,[A,B])
    tr=int(E.trace_of_frobenius())
    T=D%2+2*j
    l=(T*T+D)//4
    disc=4*p**m-tr*tr
    v0=isqrt(disc//D)
    assert disc==D*v0*v0 and v0 and tr%p and l%p
    if l==1:isos=E.automorphisms()
    else:isos=[g*f for f in E.isogenies_prime_degree(l)
               for g in f.codomain().isomorphisms(E)]
    count=0
    for v in (v0,-v0):
        ans=reconstruct(E,v,T,l)
        assert (ans is not None)==allowed,(p,D,j,v)
        if ans is None:continue
        a,f,g,delta=ans
        found=[m0 for m0 in isos if m0.scaling_factor()==delta and
               m0.x_rational_map()==f]
        assert len(found)==1
        alpha=found[0]
        for P in E.points():
            R=alpha(P)
            assert a*P+v*R==P
            assert alpha(R)-T*R+l*P==E(0)
            if not P:continue
            if not f.denominator()(P[0]):
                assert not R
            else:
                assert R==E(f(P[0]),P[1]*g(P[0]))
            count+=1
    print('q',p**m,'D',D,'l',l,'q within precision',p**m<4*l+8,
          'accepted',allowed,'comparisons',count)
    return count


if __name__=='__main__':
    set_random_seed(155)
    cases=[(5,1,1,0,4,0),(5,2,1,0,4,0),(5,3,1,0,4,0),
           (7,1,0,1,3,0),(7,2,0,1,3,0),(7,1,1,6,19,0),
           (37,1,23,1,11,0),(59,1,13,27,11,0),(137,1,31,28,7,0),
           (163,1,55,89,8,0),(13,1,5,4,43,0),(23,1,22,19,43,0)]
    cases+=[(7,1,0,1,3,1),(7,2,0,1,3,1),(13,1,1,0,4,2),
            (37,1,23,1,11,1),(73,1,26,22,3,0,False),
            (193,1,11,169,4,0,False),(37,1,14,14,11,0,False)]
    count=sum(run(*row) for row in cases)
    print('total',count)
    print('PASS')
