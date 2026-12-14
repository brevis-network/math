"""Build a genuine q=128,d=6 Hecke sample table before constructing P.

Run OPENBLAS_NUM_THREADS=4 sage -python tests/hecke_hermite_build.py
The output JSON uses the default GF(2**42, "a") binary power basis.
"""
from math import gcd
from pathlib import Path
import json

from sage.all import EllipticCurve, GF, PolynomialRing, set_random_seed
from hecke_whittaker_power import config, incidence, log
from hecke_whittaker_mixed import extract

path=Path(__file__).with_name("hecke_hermite_input.json")


def build():
    cfg=config()
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    d=6
    modulus=q*q+q+1
    u=q*q
    assert (u*u-q)%modulus==0 and (u*u+u+1)%modulus==0
    E=Q.curve()
    t=(Q[1]+XQ[1])/Q[0]
    phi=E.isogeny((N//d)*Q)
    a=phi.codomain().a4()
    B=phi.codomain().a6()+a*a
    E1=EllipticCurve(K,[1,0,0,0,B])
    X1=EllipticCurve(K,[1,t*t+t,0,0,B])
    def image(U):
        V=phi(U)
        return X1(0) if V==0 else X1(V[0],V[1]+a+t*V[0])
    R=E1(K.from_integer(2035),K.from_integer(5093))
    assert R[0] in k and R[1] in k
    XR=X1(R[0],R[1]+t*R[0])
    assert N*R==0 and all((N//p)*R!=0 for p in (2,3,5))
    assert B.to_integer()==6323 and phi.degree()==d
    H1=[i*XR for i in range(N)]
    assert set(tuple(i*image(Q)) for i in range(N//d))==set(tuple(H1[j]) for j in range(0,N,d))
    points1=X1.points()
    T1=[X1(0)]+[V for V in points1 if V!=0 and V[0]**q==V[0] and V[1]**q==V[1]]
    assert len(T1)==len(T)
    log("quotient degree",d,"image subgroup size",N//d,"marked order",N)
    cfg1=q,N,u,K,k,R,X1,XR,H1,points1,T1
    delta=extract(*incidence(cfg1,modulus),modulus)
    labels={}
    for U in T[1:]:
        V=image(E(U[0],U[1]+t*U[0]))
        c=(delta[T1.index(V)]+delta[T1.index(-V)]-2*delta[0])%modulus
        assert labels.setdefault(U[0],c)==c
    assert len(labels)==69 and labels[K.zero()]==0
    assert gcd(modulus,*labels.values())==1
    log("computed all",len(labels),"Hecke labels before constructing the large field")

    # Create the large field only after the labels have been computed.
    L=GF(2**42,"a")
    root=min(K.modulus().change_ring(L).roots(multiplicities=False),key=lambda z:z.to_integer())
    emb=K.hom([root],L)
    v=phi.x_rational_map()
    f=v.numerator()+R[0]*v.denominator()
    assert f.degree()==d
    roots=PolynomialRing(L,"Z")([emb(c) for c in f]).roots(multiplicities=False)
    assert len(roots)==d
    alpha=min(roots,key=lambda z:z.to_integer())
    assert len(set(alpha**(q**i) for i in range(d)))==d
    EJ=EllipticCurve(L,[1,0,0,0,emb(E.a6())])
    QJ=EJ(*map(emb,Q.xy()))
    phiJ=EJ.isogeny((N//d)*QJ)
    assert phiJ.codomain().a4()==emb(phi.codomain().a4())
    assert phiJ.codomain().a6()==emb(phi.codomain().a6())
    P=EJ.lift_x(alpha)
    def target(U):
        V=phiJ(U)
        return V[0],V[1]+phiJ.codomain().a4()
    if target(P)!=(emb(R[0]),emb(R[1])):
        P=-P
    assert target(P)==(emb(R[0]),emb(R[1]))
    Q0J=EJ(P[0]**q,P[1]**q)-P
    j=next(i for i in range(d) if i*(N//d)*QJ==Q0J)
    assert gcd(j,d)==1
    encoding=lambda z:int(z.to_integer())
    zs=sorted((z for z in labels if z),key=lambda z:encoding(emb(z)))
    out=[labels[z] for z in zs]
    # This check calibrates the field table only to verify it. The base
    # and all powers used for this check are absent from the output.
    stride=(q**d-1)//modulus
    pows=[(alpha+emb(z))**stride for z in zs]
    i=next(i for i,c in enumerate(out) if gcd(c,modulus)==1)
    base=pows[i]**pow(out[i],-1,modulus)
    assert all(v==base**c for v,c in zip(pows,out)) and alpha**stride==1
    assert base**modulus==1 and all(base**(modulus//p)!=1 for p in (7,337))
    assert len(zs)==68
    # A generator of the 21-bit field and a deterministic set of
    # nonzero test inputs; no target logarithms are supplied.
    g=L.gen()**(2**21+1)
    assert g**(2**21-1)==1 and all(g**((2**21-1)//p)!=1 for p in (7,127,337))
    targets=[g]+[g**i for i in [123456,654321,42,2026,1_900_001,62599,1471,2,3,7,337]]
    # These four additional target logarithms are unknown at setup.
    targets.extend([g+1,g**2+g+1,g**19+g**14+1,g**1701+g**32])
    assert len(set(targets))==16 and all(targets)
    data=dict(q=q,d=d,m=modulus,alpha=encoding(alpha),zs=[encoding(emb(z)) for z in zs],
              labels=out,label0=labels[K.zero()],targets=list(map(encoding,targets)),
              modulus=sum(int(c)<<i for i,c in enumerate(L.modulus())),
              curveB=encoding(emb(E.a6())),quotientB=encoding(emb(B)),
              pointY=encoding(P[1]),frobeniusQ=list(map(encoding,Q0J.xy())),
              marked=list(map(encoding,target(P))))
    path.write_text(json.dumps(data,indent=2)+"\n")
    log("verified all labels, wrote",path.name,"alpha",data["alpha"],"shift",j)


if __name__=="__main__":
    set_random_seed(5541)
    build()
