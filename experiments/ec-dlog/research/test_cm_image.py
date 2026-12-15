"""A full ascending kernel from the image of Frobenius minus a scalar.

The main calculation uses division polynomials, gcds and small quotient
algebras over the base field. Sage's prime-degree routes from cm-ascent
supply independent reference curves and no kernel generators.
"""
from math import gcd,isqrt
from sage.all import GF,EllipticCurve,PolynomialRing,factor,set_random_seed
from test_cm_ascent import edges,at_height


def kernel(E,m,a):
    """Polynomial of DISTINCT finite x-coordinates in (pi-a) E[m]."""
    F=E.base_field()
    q=int(F.cardinality())
    R=PolynomialRing(F,'x')
    x=R.gen()
    f=x**3+E.a4()*x+E.a6()
    a=int(a%m)
    ans=R.one()
    def put(M,g):
        nonlocal ans
        if M.degree()==0:return
        A=R.quotient(M.monic(),'v')
        t=A.gen()
        z=g(t)
        if z not in A:raise ValueError
        z=A(z)
        h=R(z.matrix().minpoly().list())
        ans=ans.lcm(h).monic()
    if m%2==0:
        if a%2==0:put(f,lambda t:t**q)
        else:
            fixed=f.gcd(pow(x,q,f)-x)
            put(f//fixed,lambda t:-t-t**q)
    M=R(E.division_polynomial(m,two_torsion_multiplicity=0)).monic()
    if M.degree()<=0:return ans
    assert f.gcd(M).degree()==0 and M.gcd(M.derivative()).degree()==0
    if a==0:
        put(M,lambda t:t**q)
        return ans
    if a==1:S,V=R.fraction_field()(x),R.fraction_field()(1)
    else:
        X,Y=E.multiplication_by_m(a)
        def at_one(g):return R(g(x,1))
        S,V=(at_one(z.numerator())/at_one(z.denominator()) for z in (X,Y))
    def rem(g,M):
        return (R(g.numerator())*R(g.denominator()).inverse_mod(M))%M
    N=M.gcd(S.denominator())
    put(N,lambda t:t**q)
    M=M//N
    if M.degree()==0:return ans
    assert M.gcd(V.denominator()).degree()==0
    same=M.gcd(pow(x,q,M)-rem(S,M))
    if same.degree()>0:
        eq=same.gcd(pow(f,(q-1)//2,same)-rem(V,same))
        # +pi gives O. -pi gives twice pi.
        def twice(t):
            r=t**q
            return (3*r**2+E.a4())**2/(4*f(r))-2*r
        put(same//eq,twice)
    M=M//same
    if M.degree()>0:
        x1=rem(S,M)
        y1=rem(V,M)
        def ordinary(t):
            a0,b0=t**q,f(t)**((q-1)//2)
            return f(t)*((b0+y1(t))/(a0-x1(t)))**2-a0-x1(t)
        put(M,ordinary)
    return ans


def quotient(E,H):
    F=E.base_field()
    R=H.parent()
    x=R.gen()
    A,B=E.a4(),E.a6()
    f=x**3+A*x+B
    h=(H**2//H.gcd(f)).monic()
    n=int(h.degree())
    # Newton sums are taken with both signs, except at 2-torsion.
    c=[h[n-j] if n>=j else F(0) for j in range(4)]
    s1=-c[1]
    s2=-(c[1]*s1+2*c[2])
    s3=-(c[1]*s2+c[2]*s1+3*c[3])
    T=3*s2+n*A
    W=5*s3+3*A*s1+2*n*B
    C=EllipticCurve(F,[A-5*T,B-7*W])
    L=h.derivative()/h
    U=(1+n)*x-s1-f.derivative()*L-2*f*L.derivative()
    V=U.derivative()
    assert U.numerator().degree()==n+1
    assert V**2*f==U**3+C.a4()*U+C.a6()
    def phi(P):
        if not P or not H(P[0]):return C(0)
        return C(U(P[0]),P[1]*V(P[0]))
    return C,phi,n+1


def run(p,D,select,depths):
    E=EllipticCurve(GF(p),[1,0] if D==4 else [0,1])
    N=int(E.cardinality())
    t=p+1-N
    f=isqrt((4*p-t*t)//D)
    assert f*f*D==4*p-t*t and f%select==0
    a=(t-f*(D%2))//2
    C=E
    expected=1
    for l,h in depths:
        assert select%(l**h)==0
        for _ in range(h):
            base=at_height(C,l)
            C=next(y.codomain() for y in edges(C,l) if at_height(y.codomain(),l)==base-1)
            expected*=l
    H=kernel(C,select,a)
    G,phi,d=quotient(C,H)
    assert G.is_isomorphic(E) and d==expected
    assert kernel(G,select,a).degree()==0
    D0=1
    for l,_ in factor(select):
        while N%(D0*l)==0:D0*=int(l)
    pts=sorted(set(D0*P for P in C.points()))
    assert len(pts)==N//D0
    images=[phi(P) for P in pts]
    assert len(set(images))==len(pts)
    assert all(int(A.order())==int(B.order()) for A,B in zip(pts,images))
    P=max(pts,key=lambda T:int(T.order()))
    A0=phi(P)
    sol={i*P:i for i in range(int(P.order()))}
    sol2={i*A0:i for i in range(int(A0.order()))}
    for X,Y in zip(pts,images):
        assert sol.get(X)==sol2.get(Y)
    print('p',p,'f_pi',f,'torsion',select,'ascent',d,'kernel x degree',
          H.degree(),'solution comparisons',len(pts))
    edges.cache_clear()
    at_height.cache_clear()
    return len(pts)


def partial(p,D,l):
    E=EllipticCurve(GF(p),[1,0] if D==4 else [0,1])
    t=int(E.trace_of_frobenius())
    f=isqrt((4*p-t*t)//D)
    a=(t-f*(D%2))//2
    F=at_height(E,l)
    assert F>1
    C=E
    records=[]
    for h in range(F,-1,-1):
        for j in range(1,F):
            H=kernel(C,l**j,a)
            G,phi,d=quotient(C,H)
            assert kernel(G,l**j,a).degree()==0
            assert d==l**max(0,j-h)
            assert at_height(G,l)==max(h,j)
            records.append((h,j,at_height(G,l),d))
        if h:C=next(y.codomain() for y in edges(C,l) if at_height(y.codomain(),l)==h-1)
    print("partial",p,"ell",l,"h,t,new h,degree",records)
    edges.cache_clear()
    at_height.cache_clear()
    return len(records)


if __name__=='__main__':
    set_random_seed(93013)
    cases=[(73,3,8,[(2,3)]),(73,3,8,[(2,1)]),(193,4,4,[(2,2)]),
        (233,4,8,[(2,3)]),(439,3,9,[(3,2)]),(349,4,9,[(3,1)]),
        (101,4,5,[(5,1)]),(109,4,5,[(5,1)]),(193,4,12,[(2,2),(3,1)]),
        (101,4,10,[(2,1),(5,1)]),(421,4,14,[(2,1),(7,1)])]
    print('total',sum(run(*c) for c in cases))
    print('partial cases',sum(partial(*v) for v in ((73,3,2),(233,4,2),(439,3,3),(349,4,3))))
    print('PASS')
