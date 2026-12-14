"""The prime-square incidence test for a proper subgroup of order 24.

The marked image R has order 120, whereas Q0 has order 24 and controls
the Frobenius period.  Only the final verification uses the 168-bit field.
Run: sage -python tests/hecke_whittaker_subgroup.py
"""
from math import gcd

from sage.all import EllipticCurve, prime_divisors, set_random_seed

from hecke_whittaker_odd import miller
from hecke_whittaker_power import absolute_root, config, incidence, hensel, log

d=24


def quotient(cfg):
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    E=Q.curve()
    t=(Q[1]+XQ[1])/Q[0]
    Q0=(N//d)*Q
    phi=E.isogeny(Q0)
    C=phi.codomain()
    a=C.a4()
    B=C.a6()+a*a
    E1=EllipticCurve(K,[1,0,0,0,B])
    X1=EllipticCurve(K,[1,t*t+t,0,0,B])
    def image(U):
        V=phi(U)
        return X1(0) if V==0 else X1(V[0],V[1]+a+t*V[0])
    R=E1(K.from_integer(345),K.from_integer(2574))
    assert R[0] in k and R[1] in k
    XR=X1(R[0],R[1]+t*R[0])
    assert N*R==0 and all((N//p)*R!=0 for p in (2,3,5))
    assert B.to_integer()==2582 and phi.degree()==d
    H1=[i*XR for i in range(N)]
    assert set(tuple(i*image(Q)) for i in range(N//d))==set(tuple(H1[j]) for j in range(0,N,d))
    assert pow(u,d,49)==1
    points1=X1.points()
    T1=[X1(0)]+[V for V in points1 if V!=0 and V[0]**q==V[0] and V[1]**q==V[1]]
    assert len(T1)==len(T)
    log("quotient degree",d,"image subgroup size",N//d,"marked order",N)
    return (q,N,u,K,k,R,X1,XR,H1,points1,T1),phi,image


def lift(cfg,cfg1,phi):
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    R=cfg1[5]
    # Find P on the fibre of R.  It has absolute binary degree 168.
    v=phi.x_rational_map()
    f=v.numerator()+R[0]*v.denominator()
    assert f.degree()==d
    factors=f.factor()
    assert sorted((g.degree(),e) for g,e in factors)==[(d//2,1)]*2
    L,w,emb=absolute_root(K,factors[0][0])
    assert L.degree()==7*d
    EJ=EllipticCurve(L,[1,0,0,0,emb(Q.curve().a6())])
    QJ=EJ(*map(emb,Q.xy()))
    phiJ=EJ.isogeny((N//d)*QJ)
    assert phiJ.codomain().a4()==emb(phi.codomain().a4())
    assert phiJ.codomain().a6()==emb(phi.codomain().a6())
    P=EJ.lift_x(w)
    def target(U):
        V=phiJ(U)
        return V[0],V[1]+phiJ.codomain().a4()
    if target(P)!=(emb(R[0]),emb(R[1])):
        P=-P
    assert target(P)==(emb(R[0]),emb(R[1]))
    Q0J=EJ(P[0]**q,P[1]**q)-P
    j=next(i for i in range(d) if i*(N//d)*QJ==Q0J)
    assert gcd(j,d)==1
    Q0=j*(N//d)*Q
    assert phi(Q0)==0 and d*Q0==0 and all((d//p)*Q0!=0 for p in (2,3))
    log("binary degree",L.degree(),"Frobenius shift",j,"times the original subgroup generator")
    return P,emb,Q0


def verify(cfg,cfg1,phi,image,delta,modulus=49):
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    T1=cfg1[10]
    E=Q.curve()
    t=(Q[1]+XQ[1])/Q[0]
    P,emb,Q0=lift(cfg,cfg1,phi)
    m=(q**d-1)//modulus
    assert (q**d-1)%modulus==0 and gcd(m,modulus)==1
    assert u*u%modulus==q%modulus and pow(u,3,modulus)==1
    def twist_back(U):
        return E(0) if U==0 else E(U[0],U[1]+t*U[0])
    powers=[(P[0]+emb(Y[0]))**m for Y in T[1:]]
    labels=[image(twist_back(U)) for U in T[1:]]
    weights=[(delta[T1.index(V)]+delta[T1.index(-V)]-2*delta[0])%modulus for V in labels]
    i=next(j for j,c in enumerate(weights) if gcd(c,modulus)==1)
    base=powers[i]**pow(weights[i],-1,modulus)
    # This independent field check may factor the displayed test modulus.
    assert base**modulus==1 and all(base**(modulus//p)!=1 for p in prime_divisors(modulus))
    assert all(base**r==v for r,v in zip(weights,powers))
    log("verified",len(powers),"anti-rational points modulo",modulus,
        "with",sum(gcd(c,modulus)==1 for c in weights),"of full order")
    EJ=P.curve()
    seen=set()
    order=N*len(T)
    Qs={tuple(i*Q0):i for i in range(d)}
    initial=X(Q0[0],Q0[1]+t*Q0[0])
    for Y in [initial]+list(points):
        if Y==0:
            continue
        U=twist_back(Y)
        Uq=E(U[0]**q,U[1]**q)
        j=Qs.get(tuple(U+Uq))
        if j is None:
            continue
        i=T1.index(image(U))
        if i in seen:
            continue
        if i==0:
            assert j==2 and gcd(pow(u,-j,modulus)-1,modulus)==1
        seen.add(i)
        x,y=emb(U[0]),emb(U[1])
        V,Vq=EJ(x,y),EJ(x**q,y**q)
        fm=miller(P,V,order)*miller(P,Vq,order)
        weight=(delta[i]*pow(u,-j,modulus)-delta[0])%modulus
        assert fm**m==base**(2*order*weight)
        if len(seen)==len(T1):
            break
    assert len(seen)==len(T1)
    log("verified all",len(seen),"rational derivatives on the quotient modulo",modulus)


if __name__=="__main__":
    set_random_seed(5541)
    cfg=config()
    cfg1,phi,image=quotient(cfg)
    delta=hensel(*incidence(cfg1))
    verify(cfg,cfg1,phi,image,delta)
