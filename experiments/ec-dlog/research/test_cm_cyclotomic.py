"""Cyclotomic factors as endomorphisms on fixed toy extension fields."""
from math import gcd,prod
from sage.all import (GF, EllipticCurve, QuadraticField, PolynomialRing, divisors,
                      euler_phi, set_random_seed, ZZ)


def test(p,D,h,sign=1):
    K=QuadraticField(-1 if D==4 else -3,'i')
    u=K.gen() if D==4 else (K.gen()-1)/2
    F=GF(p**h,'v')
    E=EllipticCurve(F,[1,0] if D==4 else [0,1])
    if sign<0:
        E=E.quadratic_twist(F.multiplicative_generator())
    base=EllipticCurve(GF(p),[1,0] if D==4 else [0,1])
    t=p+1-int(base.cardinality())
    nu=next(a+b*u for a in range(-p,p+1) for b in range(1,p+1)
            if (a+b*u).norm()==p and (a+b*u).trace()==t)

    def ab(x):
        z=x.list()+[0,0]
        a,b=(z[0],z[1]) if D==4 else (z[0]+z[1],2*z[1])
        assert a in ZZ and b in ZZ and a+b*u==x
        return int(a),int(b)
    A,B=ab(nu)
    delta=-F(A)/B
    assert (delta**2+1 if D==4 else delta**2+delta+1)==0

    def mult(r,P):
        if not P:return E(0)
        x,y=P[0],P[1]
        Q=E(-x,delta*y) if D==4 else E(delta*x,y)
        a,b=ab(r)
        return a*P+b*Q
    R=PolynomialRing(K,'t')
    factors=[]
    H=h if sign>0 else h*2
    for d in divisors(H):
        if sign<0 and h%d==0: continue
        f=R.cyclotomic_polynomial(d)
        S=f.factor()
        assert len(S)==(2 if d%D==0 else 1)
        for g,e in S:
            assert e==1
            alpha=g(nu)
            a,b=ab(alpha)
            assert F(a)+b*delta
            if H%D==0:assert 2*g.degree()<=euler_phi(H)
            factors.append(alpha)
    factors[0]*=sign
    assert prod(factors)==sign*nu**h-1
    assert prod(int(z.norm()) for z in factors)==E.cardinality()
    pts=list(E.points())
    for P in pts[::max(1,len(pts)//13)]:
        if P and sign>0:assert mult(nu,P)==E(P[0]**p,P[1]**p)
        assert not mult(prod(factors),P)
    def solve(P,Q):
        step=1
        ans=0
        for i,alpha in enumerate(factors):
            mu=prod(factors[i+1:],start=K.one())
            B0=mult(mu,P)
            H=mult(mu,Q)
            assert not mult(alpha,B0) and not mult(alpha,H)
            r=int(B0.order())
            x=next((j for j in range(r) if j*B0==H),None)
            if x is None:return None
            ans+=step*x
            step*=r
            Q=Q-x*P
            P=r*P
            assert not mult(mu,P) and not mult(mu,Q)
        assert not P and not Q
        return ans,step
    good=bad=0
    for P in [pts[0],pts[1],pts[len(pts)//3],pts[-1]]:
        r=int(P.order())
        table={j*P:j for j in range(r)}
        for Q in [i*P for i in (0,1,-1,2,5)]+pts[::max(1,len(pts)//5)]:
            expected=(table[Q],r) if Q in table else None
            assert solve(P,Q)==expected
            if expected is None:bad+=1
            else:good+=1
    print("p",p,"D",D,"h",h,"sign",sign,"N",int(E.cardinality()),
          "factor norms",sorted(int(x.norm()) for x in factors),
          "yes",good,"no",bad)
    return good,bad


if __name__=='__main__':
    set_random_seed(1793)
    rows=[test(p,D,h) for p,D,h in ((5,4,2),(5,4,3),(5,4,4),(7,3,2),(7,3,3),(13,3,3))]
    rows+=[test(p,D,h,-1) for p,D,h in ((5,4,2),(5,4,4),(7,3,3))]
    print("logarithms",sum(t[0] for t in rows),"nonmembers",sum(t[1] for t in rows))
    print("PASS")
