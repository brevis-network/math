"""Quadratic interpolation for an irreducible cubic, odd m and q=2 modulo 3."""
from sage.all import GF, EllipticCurve, set_random_seed, PolynomialRing


def triple(p,m):
    assert p%3==2 and m%2
    q=p**m
    F=GF(p**(6*m),name='w')
    g=F.multiplicative_generator()
    h=(F.order()-1)//(q-1)
    b=g**h
    rho=g**(h//2)
    assert rho**q==-rho
    y=g**(q**3+1)
    assert y**(q**3)==y and y**q!=y
    return q,F,b,rho,[y**(q**j) for j in range(3)]


def moebius(h,p,q):
    s=h[0]
    a=(h[2]-s)/(h[2]-h[1])
    r=a*(s-h[1])
    assert r and a!=0 and a!=1 and a!=a**p
    A=a-a**p
    beta=s-r/A
    mu=s**p+r**p/A
    c=-r**(p+1)/A**2
    assert [z**q for z in (mu,beta,c)]==[mu,beta,c]
    assert all(mu+c/(x-beta)==x**p for x in h)
    assert (-c)**((q-1)//2)==1
    return s,a,r,beta,mu,c


def verify_chart(p,D,A,l,S,t,roots):
    K=t.parent()
    a=A+l
    r=2*S*l
    N,J=S-r/(a-a**p),t**p-t
    M=S**p+r**p/(a-a**p)
    c=-r**(p+1)/(a-a**p)**2
    G=1+J**(p-1)
    R=(1-G**p)/G**(p+1)
    assert l**(2*p)==(A-A**p)**(p+1)*R**p
    B=(A-A**p)/G**p
    U=t**(p*p)
    labels=[K(i) for i in range(p)]+[None]
    vals={}
    for i in labels:
        W=A**p+B*(1 if i is None else (U+i)**(p-1))
        assert W**p==A**p+l**(2*p)/(W-A**p)
        X=S+r/(W-a)
        assert X**p==-M-c/(X-N)
        if roots is not None:assert W==roots[i]
        val=A**p-a+B if i is None else (A**p-a)*(U+i)+B*(U**p+i)
        assert val and X!=N
        vals[i]=(X-N)/val**(p-1)
    assert len(set(vals.values()))==1


def cusp(p):
    F=GF(p**2,name='f')
    g=F.multiplicative_generator()
    D=(p+1)//2
    iota=g**((p**2-1)//4)
    R=PolynomialRing(F,'Z')
    z=R.gen()
    G=1+(z**p-z)**(p-1)
    A=g
    value=A*(A-1)/(A-A**p)**(p+1)
    poly=1-G**p-value*G**(p+1)
    V=min((v for v,n in poly.factor()),key=lambda v:v.degree())
    K=F.extension(V,'t')
    t=K.gen()
    assert poly(t)==0 and poly.derivative()(t)!=0
    J=t**p-t
    L=iota*(A**p-A)**D * J**(p*(p-1)//2)/(1+J**(p-1))**D
    assert L**2==A*(A-1)
    for l in (L,-L):
        a=A+l
        assert a**p!=a
        xx=[K.one()]+[(1+2*l/(i-a))**2 for i in (K.zero(),K.one())]
        assert xx[0]!=xx[1]==xx[2]
        verify_chart(p,D,K(A),l,K.one(),t,None)
    print('cusp p=%d node_order=1 discriminant_order=2 charts=2'%p)


def check(p,m):
    q,F,b,rho,j=triple(p,m)
    D=(p+1)//2
    e=(p-1)//2
    labels=[F(i) for i in range(p)]+[None]
    small=[F.zero()]+[b**i for i in range(min(q-1,9))]
    FF=PolynomialRing(F,'z')
    z=FF.gen()
    cnt=0
    offsets=set()
    for u in small:
        h=[x+u*x**2 for x in j]
        if len(set(h))<3:continue
        s,a,r,beta,mu,c=moebius(h,p,q)
        norm=c/rho**(p*(p-1))
        assert norm**((q-1)//2)==1
        gam=norm.sqrt()
        assert gam**q==gam
        for t in small[1:]:
            T=rho*t
            J=T**p-T
            if not J:continue
            G=1+J**(p-1)
            f=J/rho
            for C in (z**D-gam/f**(p*e)).roots(multiplicities=False):
                if C**q!=C:continue
                H=(-C*G-beta-mu**(p**(m-1)))/2
                if H**q!=H or H+s==0:continue
                aa=[x+H for x in h]
                ee=[x*x for x in aa]
                if len(set(ee))<3:continue
                t0=-2*H**p-beta**p-mu
                assert t0==(C*G)**p and C**(p+1)*J**(p*(p-1))==c
                xx={i:C if i is None else C*(T**p+i)**(p-1) for i in labels}
                assert len(set(xx.values()))==p+1
                assert all(x**(p+1)-t0*x+c==0 for x in xx.values())
                assert all(x**q==xx[-i] for i,x in xx.items() if i is not None)
                # Chart at the prescribed endpoint.
                S=H+s
                A=a-r/(2*S)
                l=a-A
                if A**p==A:continue
                def Y(Z):return S*(Z-A+l)/(Z-A-l)
                def Z(y):return A+l*(y+S)/(y-S)
                def N(u0):return A+l*l/(u0-A)
                assert Y(F.zero())==aa[1] and Y(F.one())==aa[2]
                zs={i:Z(x+beta+H) for i,x in xx.items()}
                B=zs[None]-A**p
                b0=(zs[F.zero()]-A**p)/B
                b1=(zs[F.one()]-A**p)/B
                U0=(1-b1)/(b1-b0)
                t1=U0**(p**(6*m-2))
                verify_chart(p,D,A,l,S,t1,zs)
                pts=[]
                for twist in (F.one(),b):
                    root=(twist**3*(h[0]-beta)*(h[1]-beta)*(h[2]-beta)*C**3/c**3).sqrt()
                    sign=(root**q/root)*(-1)**e
                    assert sign in [1,-1]
                    sign=1 if sign==1 else -1
                    E=EllipticCurve(F,[0,-twist*sum(ee),0,twist**2*(
                        ee[0]*ee[1]+ee[1]*ee[2]+ee[2]*ee[0]),
                        -twist**3*ee[0]*ee[1]*ee[2]])
                    P={}
                    for i,x in xx.items():
                        V=x+beta
                        U=V+H
                        assert V**p+mu+c/x==-2*H**p
                        assert U!=S
                        W=Z(U)
                        assert Y(W)==U and Y(N(W))==-U
                        assert W**p==A**p+l**(2*p)/(W-A**p)
                        L=W-A**p
                        assert L**(p+1)-(A-A**p)**p*L==l**(2*p)
                        y=root*(F.one() if i is None else (T**p+i)**(3*e))
                        for j0,h0 in enumerate(h):
                            assert U**2-ee[j0]==(h0-beta)*x/c*(U+aa[j0])**(p+1)
                            y*=(U+aa[j0])**D
                        P[i]=E(twist*U**2,y)
                    ok=0
                    for i in range(1,e+1):
                        Q=P[F(i)]
                        assert E(Q[0]**q,Q[1]**q)==sign*P[-F(i)]
                        R=2*(Q+int(sign)*P[-F(i)])
                        assert all(x**q==x for x in R)
                        ok+=int(not R.is_zero())
                    pts.append((int(sign),ok))
                assert pts[0][0]==-pts[1][0]
                offsets.add(u)
                cnt+=1
                if cnt>=4:
                    print('p=%d m=%d tables=%d roots=%d twists=%s'%
                          (p,m,cnt,cnt*(p+1),sorted(pts)))
                    return
    assert cnt>0
    print('p=%d m=%d tables=%d roots=%d'%(p,m,cnt,cnt*(p+1)))


def cover(p,m):
    q,F,b,rho,j=triple(p,m)
    e=(p-1)//2
    D=e+1
    field=[F.zero()]+[b**i for i in range(q-1)]
    # h_i = j_i + u*j_i^2.  Express h_i^2 in the 1,j,j^2 basis.
    S=sum(j)
    P=j[0]*j[1]+j[1]*j[2]+j[0]*j[2]
    R=j[0]*j[1]*j[2]
    powers={}
    for C in field[1:]:powers.setdefault(C**D,[]).append(C)
    maps=[]
    for u in field[:6]:
        hh=[x+u*x**2 for x in j]
        s,a,r,beta,mu,c=moebius(hh,p,q)
        v1=-2*u*P+u**2*(R-S*P)
        v2=1+2*u*S+u**2*(S**2-P)
        assert v1*u!=v2
        assert all(x**2==v1*t+v2*t**2+2*u*R+u**2*S*R for x,t in zip(hh,j))
        gam=(c/rho**(p*(p-1))).sqrt()
        row={w:0 for w in field}
        for t in field:
            h=(rho*t)**p-rho*t
            if h==0:continue
            for C in powers.get(gam/(h/rho)**(p*e),[]):
                H=(-C*(1+h**(p-1))-beta-mu**(p**(m-1)))/2
                if not v2+2*u*H:continue
                w=(v1+2*H)/(v2+2*u*H)
                assert w in row and w*u!=1
                row[w]+=1
        assert max(row.values())<=p*(p*p-1)//2
        maps.append(row)
    hits=[sum(row[w] for row in maps) for w in field]
    print('q=%d maps=%d mass=%d covered=%d second=%d'%
          (q,len(maps),sum(hits),sum(x>0 for x in hits),sum(x*x for x in hits)))


if __name__=='__main__':
    set_random_seed(5510)
    for row in ((5,3),(11,3),(5,5),(17,3)):
        check(*row)
    for row in ((5,3),(5,5),(11,3)):
        cover(*row)
    for k in (5,7,11):cusp(k)
    print('PASS')
