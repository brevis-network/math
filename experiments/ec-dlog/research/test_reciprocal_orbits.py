"""Finite tests of the conjugate pair over a quadratic field and the cusp."""
from math import lcm
from sage.all import GF, PolynomialRing, set_random_seed


def fixed(p,m,r):
    q=p**m
    k=p**r
    d=k+1
    n=lcm(4*m,2*r)
    F=GF(p**n,name='x')
    g=F.multiplicative_generator()
    top=p**n-1
    b=g**(top//(q*q-1))
    s=g**(top//(k-1))
    field=[F.zero()]+[s**j for j in range(k-1)]
    assert len(set(field))==k
    def G(t):return 1+(t**k-t)**(k-1)
    def R(t):return (1-G(t)**k)/G(t)**d
    def J(y):return y**d/(1-y)
    cases={}
    for j in range(min(q*q-1,200)):
        t=g**((top//(2*(q*q-1)))*(2*j+1))
        if not G(t) or not R(t):continue
        z=R(t)
        assert z**(q*q)==z
        for l in range(1,q*q-1):
            y=b**l
            if y**q==y:continue
            lam=z*J(y)
            if lam==1 or lam**(q+1)!=1 or z*J(y**q)==1:continue
            delta=(1-y)**k
            if lam**((q+1)//2)!=delta**((q*q-1)//2):continue
            typ=int(lam**((q+1)//2)==1)
            if typ in cases:continue
            cases[typ]=(t,y,lam,delta)
            break
        if cases:break
    assert cases
    for typ,(t,y,lam,delta) in cases.items():
        alpha=y/(1-y)
        a=alpha**k
        assert delta==1/(1+a)
        C=alpha/G(t)
        U=t**k
        assert C*(C**k-a)/(1+a)==lam
        def root(T,i):
            S=T**k
            return alpha/G(T)*(1 if i is None else (S+i)**(k-1))
        labels=field+[None]
        pts=[root(t,i) for i in labels]
        assert len(set(pts))==d
        assert all(x**d-a*x==(1+a)*lam for x in pts)
        for h in [s,s**2,1+s,field[-1]]:
            if not h:continue
            T=t/(1+h*t)
            assert R(T)==R(t)
            for i,x in zip(labels,pts):
                j=1/h if i is None else None if 1+h*i==0 else i/(1+h*i)
                assert root(T,i)==root(t,j)
        z=y*y**q
        coeff=1+z-R(t)*R(t**q)*z**d
        assert coeff==y+y**q and coeff**2!=4*z
        for eta in (y,y**q):
            assert eta**2-coeff*eta+z==0
            assert R(t)*J(eta)*R(t**q)*J(z/eta)==1
        gamma=lam.sqrt()
        theta=delta.sqrt()
        for x in pts:
            Y=theta*x*(x+1)**(d//2)
            assert Y**2==x*(x+1)*(x+lam)
            v=lam*x**q
            w=gamma**3*Y**q
            assert w**2==v*(v+1)*(v+lam)
        print('q=%d k=%d sign=%d labels=%d conjugation and local permutations OK'%
              (q,k,2*typ-1,d))


def cusp(p,r):
    # Smaller k for an independent polynomial check at the two opposite cusps.
    k=p**r
    d=k+1
    e=k*(k-1)
    F=GF(p**(2*r),name='b')
    t0=F.multiplicative_generator()
    R=PolynomialRing(F,'s')
    S=R.gen()
    U=S**d
    V=t0+S**e
    def pair(t):
        g=1+(t**k-t)**(k-1)
        return 1-g**k,g**d
    a,b=pair(U)
    u,v=pair(V)
    assert (a.valuation(),b.valuation(),u.valuation(),v.valuation())==(e*d,0,0,e*d)
    leading=a[e*d]*u[0]/(b[0]*v[e*d])
    choices=[x for x in F if x and (1+x-leading*x**d)**2!=4*x]
    assert choices
    print('k=%d cusp_orders=(%d,%d) good_products=%d'%(k,e*d,-e*d,len(choices)))


if __name__=='__main__':
    set_random_seed(735)
    for row in ((5,1,3),(7,1,3),(5,2,3),(7,2,3)):
        fixed(*row)
    for row in ((3,1),(5,1),(7,1),(3,2)):
        cusp(*row)
    print('PASS')
