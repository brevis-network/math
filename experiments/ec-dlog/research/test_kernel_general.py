"""Fixed small examples in characteristic dividing the cyclic order.

Compare the projected section with the direct kernel, including jets. Compare
binary quotient steps and denominators with the direct (unsplit) Vélu map.
"""
from math import prod, gcd, isqrt
from itertools import combinations_with_replacement
from sage.all import GF,PolynomialRing,EllipticCurve,set_random_seed
from test_kernel_oracle import normalizer,calibrate,table,jets,velu
from test_kernel_at_infinity import coefficients

# For each tuple the data after p,d are c+pb for the element c+b*sqrt(d).
cases=[(5,2,2,0,2,5,5),(5,2,2,0,1,10,10),(5,2,2,6,1,14,15),
       (5,2,2,11,4,6,20),(5,2,2,10,1,6,25),(5,2,2,6,8,13,30),
       (5,2,2,1,5,7,35),(7,3,0,2,1,7,7),(7,3,0,2,8,10,21),
       (7,3,8,2,4,9,28),(7,3,8,17,13,16,42),(7,3,1,17,0,26,49),
       (7,3,8,7,0,27,56),(7,3,1,7,1,16,63),(11,2,1,5,0,4,11),
       (11,2,11,2,0,11,110),(11,2,1,15,1,25,121),(11,2,11,23,0,37,132),
       (13,2,0,16,7,90,13),(13,2,0,16,1,36,169),(17,3,1,3,2,8,17),
       (19,2,0,4,2,95,19),(23,5,1,26,54,108,23),(29,2,1,11,1,10,29),
       (31,3,1,15,0,186,31),(37,2,0,3,5,296,37)]


def data(row,large):
    p,d,a,b,x,y,M=row
    F=GF(p**(12 if large else 2),'w')
    z=F(d).sqrt()
    field=lambda c:F(c%p)+(c//p)*z
    E=EllipticCurve(F,[field(a),field(b)])
    P=E(field(x),field(y))
    assert M*P==E(0) and all(j*P!=E(0) for j in range(1,M))
    return E,P,M


def vector(M):
    for r in range(2,6):
        for v in combinations_with_replacement(range(1,isqrt(M)+1),r):
            if gcd(*v)==1 and sum(i*i for i in v)==M:return v
    raise AssertionError(M)


def test_projection(E,P,M):
    F=E.base_ring()
    A,B=E.a4(),E.a6()
    vec=vector(M)
    S=PolynomialRing(F,'X')
    X=S.gen()
    roots=sorted((X**3+A*X+B).roots(multiplicities=False),key=str)
    assert len(roots)==3
    g=prod(X-(j*P)[0] for j in range(1,1+(M-1)//2))
    h=normalizer(P,A,B,M)
    R=S.quotient(X**2,'eps')
    allchoices,nz=calibrate(A,B,P,M,vec,roots,h,R,R.gen())
    U,c=next((U,c) for U,c in allchoices if c)
    V=E.isogeny(P)
    assert V.kernel_polynomial().list()==g.list()
    As,Bs=coefficients(P,M,A,B,roots[0],h,vec,roots,U,c,g)
    assert (As,Bs)==(V.codomain().a4(),V.codomain().a6())
    T=next(E.lift_x(F.gen()+i) for i in range(100) if E.is_x_coord(F.gen()+i))
    R=S.quotient(X**6,'eps')
    s=jets(A,B,P,M,vec,roots,h,U,c,T,R,R.gen())
    assert s==g((2*T)[0]+R.gen()) and s.lift()[0]
    tab=table(A,B,P,T[0],T[1],M,vec,roots,h)
    for u,t in allchoices:assert tab(u)==t*(2*T[1])**M*s.lift()[0]
    return len(allchoices),nz


def binary(E,P,M):
    K=[j*P for j in range(1,M)]
    w=E.isogeny(P)
    S=PolynomialRing(E.base_ring(),'X')
    X=S.gen()
    U=X
    D=S.one()
    Z=P
    C=E
    m=M
    steps=0
    while m%2==0:
        Y=(m//2)*Z
        e=Y[0]
        A,B=C.a4(),C.a6()
        t=3*e*e+A
        B1=B-7*(5*e**3+3*A*e+2*B)
        C1=EllipticCurve(C.base_ring(),[A-5*t,B1])
        U,D=U*(U-e*D)+t*D**2,D*(U-e*D)
        if m==2:Z=C1(0)
        else:
            z=Z[0]-e
            Z=C1(Z[0]+t/z,Z[1]*(1-t/z**2))
        m//=2
        C=C1
        steps+=1
    if m>1:
        g=prod(X-(j*Z)[0] for j in range(1,(m+1)//2))
        N=C.isogeny(Z)
        C=N.codomain()
        T=U/D
        W=N.x_rational_map()(T)
        D=S(D**m*g(T)**2)
        U=S(W*D)
    assert C==w.codomain()
    assert U.is_monic() and D.is_monic() and U.gcd(D)==1
    assert D==prod(X-T[0] for T in K)
    assert U/D==w.x_rational_map()(X)
    assert all(D(T[0])==0 for T in K)
    # Also check on two non-pole points by direct additions.
    F=E.base_ring()
    count=0
    for i in range(30):
        a=F.gen()+i
        if E.is_x_coord(a) and D(a):
            R=E.lift_x(a)
            assert velu(E,P,M,R)==(U(a)/D(a),R[1]*(U/D).derivative()(a))
            count+=1
        if count==2:break
    assert count==2
    return steps,len(K)


if __name__=='__main__':
    set_random_seed(24718)
    totals=[0]*6
    for row in cases:
        E,P,M=data(row,True)
        if M%2:
            n,nz=test_projection(E,P,M)
            counts=(1,n,nz,0,0,0)
        else:
            k,l=binary(E,P,M)
            counts=(0,0,0,1,k,l)
        totals=[a+b for a,b in zip(totals,counts)]
        print("p",row[0],"order",M,"counts",counts,flush=True)
    print("odd, choices, nonzero, even, binary steps, poles",totals)
    print("PASS")
