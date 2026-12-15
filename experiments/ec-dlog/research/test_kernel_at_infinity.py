"""Extract the reversed kernel polynomial at nonzero 2-torsion points."""
from sage.all import GF,PolynomialRing,EllipticCurve,set_random_seed
from test_kernel_oracle import normalizer,calibrate,table
from math import prod


def coefficients(P,M,A,B,r,h,vec,roots,U,c,g):
    F=P.base_ring()
    S=PolynomialRing(F,'e')
    R=S.quotient(S.gen()**8,'e')
    y=R.gen()
    x=R(r)
    for _ in range(4):
        x-=(x**3+A*x+B-y*y)/(3*x*x+A)
    assert x**3+A*x+B==y*y
    z=2*y
    N=(3*x*x+A)**2-2*x*z*z
    assert N.lift()[0]
    invX=z**2/N
    d=(M-1)//2
    w=table(A,B,P,x,y,M,vec,roots,h,True)(U)/c
    allcoeff=list(reversed(g.list()))
    assert w==z*sum(v*N**(d-i)*z**(2*i) for i,v in enumerate(allcoeff))
    found=[]
    rem=w/N**d
    for i in range(4):
        t=z*invX**i
        a=rem.lift()[2*i+1]/t.lift()[2*i+1]
        found.append(a)
        rem-=a*t
    assert not rem and found==(allcoeff+[F(0)]*4)[:4]
    _,b1,b2,b3=found
    S1=-b1
    S2=-b1*S1-2*b2
    S3=-b1*S2-b2*S1-3*b3
    As=A-10*(3*S2+d*A)
    Bs=B-14*(5*S3+3*A*S1+2*d*B)
    return As,Bs


def run(data,vec):
    p,a,b,x,y,M=data
    S0=PolynomialRing(GF(p),'u')
    t=S0.gen()
    d=max(z.degree() for z,_ in (t**3+a*t+b).factor())
    F=GF(p**(2*d),'z')
    A,B=F(a),F(b)
    E=EllipticCurve(F,[A,B])
    P=E(x,y)
    assert P.order()==M
    S=PolynomialRing(F,'X')
    X=S.gen()
    roots=sorted((X**3+A*X+B).roots(multiplicities=False),key=str)
    g=prod(X-(j*P)[0] for j in range(1,1+(M-1)//2))
    h=normalizer(P,A,B,M)
    R=S.quotient(X**2,'eps')
    U,c=next((U,c) for U,c in calibrate(A,B,P,M,vec,roots,h,R,R.gen())[0] if c)
    G=E.isogeny(P)
    assert G.kernel_polynomial().list()==g.list()
    for r in roots:
        As,Bs=coefficients(P,M,A,B,r,h,vec,roots,U,c,g)
        assert (As,Bs)==(G.codomain().a4(),G.codomain().a6())
    # At nonzero 2-torsion, the preimage equation is non-reduced.
    form=(3*X**2+A)**2-8*X*(X**3+A*X+B)
    for r in roots:
        L=form-4*r*(X**3+A*X+B)
        assert L.gcd(L.derivative()).degree()==2
        assert L.gcd(X**3+A*X+B).degree()==0
    print("p",p,"M",M,"reversed degree",g.degree(),"infinity lifts",len(roots),
          "nonreduced fibres",len(roots),flush=True)


if __name__=='__main__':
    set_random_seed(14217)
    cases=[((5,2,1,0,1,7),(1,1,1,2)),((11,1,7,1,3,5),(1,2)),
           ((19,0,5,1,5,9),(1,2,2)),((31,1,18,10,6,15),(1,1,2,3)),
           ((31,1,17,1,9,25),(3,4)),((37,1,15,2,5,27),(1,1,5)),
           ((7,3,2,0,3,9),(1,2,2)),((53,1,1,0,1,29),(2,3,4)),
           ((59,2,25,0,5,61),(3,4,6))]
    for D,V in cases:run(D,V)
    print("PASS")
