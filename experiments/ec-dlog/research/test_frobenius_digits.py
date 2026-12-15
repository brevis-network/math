"""Fixed integer and toy finite-field identities for frobenius-digits.md."""
from math import isqrt
from itertools import product
from sage.all import GF, ZZ, EllipticCurve, PolynomialRing, PowerSeriesRing, matrix, set_random_seed


def formal_reduce(z,B,t):
    a=b=0
    for c in reversed(z):
        a,b=c-B*b,a+t*b
    return a,b


def digits(i,B,t):
    limit=4*(i.bit_length()+2)//(B.bit_length()-1)+4
    a,b=i,0
    z=[]
    for _ in range(limit):
        d=(a+B//2)%B-B//2
        h=(a-d)//B
        a,b=b+t*h,-h
        z.append(d)
    assert max(abs(a),abs(b))<=B
    z.extend((a,b))
    assert formal_reduce(z,B,t)==(i,0)
    return z


def integer_checks():
    count=rep=0
    for B in (25,49,121,169,625,1331):
        for t in range(-isqrt(4*B),isqrt(4*B)+1):
            for i in [*range(55),B**3+5,2**19+37,2**64-1,10**47+71,2**129-2]:
                digits(i,B,t)
                rep+=int(t*t==4*B)
                count+=1
    print('Formal scalar expansions=%d including repeated roots=%d'%(count,rep))
    # Exact collision classes in translated small boxes, including signed carries.
    for B,t in ((25,-10),(25,4),(49,14),(121,9)):
        p=1000003
        a=6
        total=0
        maxc=0
        polys=[]
        for h in product(range(-3,4),repeat=a-2):
            if not any(h):continue
            v=[0]*a
            for i,c in enumerate(h):
                v[i]+=B*c
                v[i+1]-=t*c
                v[i+2]+=c
            assert formal_reduce(v,B,t)==(0,0)
            assert (B-abs(t)-1)**2*sum(c*c for c in h)<=sum(c*c for c in v)
            polys.append(v)
        limit=4*a*B*B//(B-abs(t)-1)**2
        b=isqrt(limit)
        diffs=[h for h in product(range(-b,b+1),repeat=a-2) if 0<sum(c*c for c in h)<=limit]
        theta=next(z for z in range(1,p) if (z*z-t*z+B)%p and
                   all(sum(c*pow(z,i,p) for i,c in enumerate(v))%p for v in diffs))
        for s in (0,2,B,2*B+7,B*B-1):
            z=digits(s,B,t)
            z=z[:a]
            assert formal_reduce(z,B,t)==(s,0)
            tags=set()
            for v in [[0]*a]+polys:
                w=[x+y for x,y in zip(z,v)]
                if sum(x*x for x in w)>a*B*B:continue
                assert formal_reduce(w,B,t)==(s,0)
                r=sum(c*pow(theta,i,p) for i,c in enumerate(w))%p
                assert r not in tags
                tags.add(r)
                total+=1
            maxc=max(maxc,len(tags))
        print('B=%d t=%d carry_vectors=%d representatives=%d max_class=%d'%(B,t,len(polys),total,maxc))


def net(v,P):
    E=P[0].curve()
    K=E.base_field()
    size=sum(abs(i) for i in v)
    if size==0:return K.zero()
    R=PolynomialRing(K,'w')
    w=R.gen()
    rows=[]
    g=K.one()
    for i,c in enumerate(v):
        if not c:continue
        eps=1 if c>0 else -1
        m=abs(c)
        h=m*(m-1)//2
        x,y=P[i].xy()
        y0=eps*y
        y1=(3*x*x+E.a4())/(2*y0)
        y2=(3*x-y1*y1)/(2*y0)
        assert m<=3
        a=x+w
        b=y0+y1*w+y2*w*w
        fun=[R.one()]+[a**(j//2) if j%2==0 else b*a**((j-3)//2) for j in range(2,size+1)]
        rows.extend([[f[l] for f in fun] for l in range(m)])
        g*=(-1)**h*eps**(m*size+sum(m*abs(e) for e in v[i+1:]))*(-2*eps*y)**h
        for j in range(i+1,len(v)):
            if v[j]*c>0:
                g/=(P[j][0]-x)**(m*abs(v[j]))
    return g*matrix(K,rows).det()


def series_check(P,q,exps,u):
    # W_(2,-1)=2y_1(y_2+y_1)+(3x_1^2+A)(x_2-x_1) on a short curve.
    # Here the two blocks share the middle point. At S=0 use y^2=x^3+x^2.
    E=P[0].curve()
    K=E.base_field()
    deg=3*sum(e-1 for e in exps)
    R=PowerSeriesRing(K,'s',default_prec=deg+2)
    s=R.gen()
    f=K.multiplicative_generator()
    X=[]
    Y=[]
    W=[]
    for j,Q in enumerate(P):
        x,y=Q.xy()
        w=f**(j+3)
        a=w*w-1
        xj=a+s*(x-a)
        D=xj**3+(1-s)*xj**2+s*(E.a4()*xj+E.a6())
        v=R(w*a).add_bigoh(deg+2)
        for _ in range((deg+2).bit_length()):
            v=(v+D/v)/2
        assert (v*v-D).valuation()>=deg+1
        X.append(xj)
        Y.append(v)
        W.append(y)
    def evalbranch(sgn):
        J=R.one()
        for j,e in enumerate(exps):
            x,y=X[j],Y[j]*sgn[j]
            r,t=X[j+1],Y[j+1]*sgn[j+1]
            J*=(2*y*(t+y)+(3*x*x+2*(1-s)*x+s*E.a4())*(r-x))**(e-1)
        return J
    out=R.zero()
    for signs in product((-1,1),repeat=3):
        H=evalbranch(signs)
        for z,y,Y0 in zip(signs,W,Y):
            H*=(y+z*Y0)/(2*z*Y0)
        out+=H
    assert out[deg+1]==0
    val=sum(out[j] for j in range(deg+1))
    prod=K.one()
    for i,e in enumerate(exps):
        prod*=net([2,-1],P[i:i+2])**(e-1)
    assert val==prod
    # D_(2,-1)=7, so the weight has exponent six.
    assert u**(6*(1-q))*val==int(bool(prod))
    print('Shared-branch interpolation: degree<=%d, 8 joint branches, endpoint verified.'%deg)


def twists(p,m,h,a,b):
    q=p**m
    K=GF(q**h,name='v')
    gen=K.multiplicative_generator()
    c=(q**h-1)//(q-1)
    assert c%h==0
    u=gen**(c//h)
    zeta=u**(q-1)
    assert zeta.multiplicative_order()==h
    a0,b0=K(a),K(b)
    A,D=a0/u**4,b0/u**6
    assert A**q==A and D**q==D
    E=EllipticCurve(K,[a0,b0])
    g=gen**c
    raw=[]
    for j in range(q-1):
        x=g**j
        d=x**3+A*x+D
        if not d or not d.is_square():continue
        y=d.sqrt()
        if y**q!=y:continue
        P=E(u*u*x,u**3*y)
        if P[0]**(p*p)==P[0]:continue
        raw.append(P)
        if len(raw)==6:break
    assert len(raw)>=3
    def F(P,k):
        return E(0) if not P else E(P[0]**k,P[1]**k)
    t=p+1-int(EllipticCurve(GF(p),[a,b]).cardinality())
    T=t*t-2*p
    B=p*p
    for P in raw:
        assert F(P,B*B)-T*F(P,B)+B*P==E(0)
        assert F(P,q)==E(zeta**2*P[0],zeta**3*P[1])
        for i in (0,1,7,q+1):
            acc=E(0)
            for d in reversed(digits(i,B,T)):
                acc=F(acc,B)+d*P
            assert acc==i*P
    offsets=list(range(0,m,2))+[m]
    exps=[p**(r-l) for l,r in zip(offsets,offsets[1:])]
    V=[(0,0,0),(1,1,0),(2,-1,0),(1,0,-2),(3,-2,1),(1,2,3),(-1,-1,-1),(0,2,0)]
    count=0
    initial=raw[:3]
    cols=[[F(P,p**j) for P in initial] for j in offsets[:-1]]
    for v in V:
        x=net(v,initial)
        val=K.one()
        dv=sum(i*i for i in v)-sum(v[j]*v[i] for j in range(len(v)) for i in range(j))
        real=u**(1-dv)*x
        assert real**q==real
        for block,k,e in zip(cols,offsets,exps):
            f=net(v,block)
            assert f==x**(p**k)
            val*=f**(e-1)
        assert zeta**(1-dv)*val==int(bool(x))
        count+=1
    # Inject a genuine nonzero-index zero by adding a dependent point.
    for P in raw:
        Q=2*P
        if not Q or Q[0]==P[0] or not Q[1]:continue
        assert net((2,-1),[P,Q])==0
        break
    else:raise AssertionError('no suitable doubled point')
    orbit=[F(raw[0],B**j) for j in range(9)]
    union={F(P,p**u)[0] for P in orbit[:6] for u in offsets[:-1]}
    assert len(union)<=6+(m-1)//2
    print('p=%d m=%d twist=%d trace_B=%d repeated=%s blocks=%s checks=%d orbit_x=%d'%
          (p,m,h,T,T*T==4*B,exps,count+1,len(union)))
    if (p,m,h)==(5,3,2):
        assert len({Q[0] for Q in orbit[:3]})==3
        series_check(orbit[:3],q,exps,u)


if __name__=='__main__':
    set_random_seed(7193)
    integer_checks()
    for row in ((5,3,2,1,1),(5,5,4,1,0),(5,3,6,0,1),(7,5,6,0,1),
                (11,5,2,1,4),(11,3,4,1,0),(13,7,1,1,2),(13,3,6,0,1)):
        twists(*row)
    print('PASS')
