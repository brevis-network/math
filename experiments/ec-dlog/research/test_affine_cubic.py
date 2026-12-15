"""Tiny fields for the affine cubic construction, including twists and inertia."""
from math import lcm
from sage.all import GF, EllipticCurve, PolynomialRing, set_random_seed


def test_table(p, m, r, typ):
    q=p**m
    k=p**r
    d=k+1
    F=GF(p**lcm(2*m,3*m,r), name='b')
    z=F.multiplicative_generator()
    h=(F.order()-1)
    b=z**(h//(q-1))
    labels=[F.zero()]+[z**(j*(h//(k-1))) for j in range(k-1)]+[None]
    if typ==1:
        base=F.one()
    if typ==2:
        base=z**(h//(2*(q-1)))
    if typ==3:
        assert (q-1)%3==0 and (k-1)%3==0
        base=z**(h//(3*(q-1)))
    if typ==4:
        assert q%3==2 and r==3 and m%3
        base=z**(h//(k-1))
        hh=[base**(q**i) for i in range(3)]
        tr=sum(hh)
        hh=[x-tr/3 for x in hh]
    else:
        hh=([F.zero(),base,-base] if typ!=3 else [base**(q**i) for i in range(3)])
    assert sum(hh)==0 and {x**q for x in hh}==set(hh)
    a=base**(k-1)
    assert a**q==a and all(x**k==a*x for x in hh)
    A=[F.zero()]+[b**i for i in range(q-1)]
    rho=z**(h//(2*(q-1)))
    assert rho**q==-rho
    pi={i:(-i**q if i is not None else None) for i in labels}
    seen=set()
    cycles=[]
    for i in labels:
        if i in seen:continue
        v=[]
        j=i
        while j not in seen:
            seen.add(j)
            v.append(j)
            j=pi[j]
        assert i==j and 2*r%len(v)==0
        if len(v)%2==0:cycles.append(v)
    assert cycles
    def G(T):
        return 1+(T**k-T)**(k-1)
    for u in A:
        tt=[x+u for x in hh]
        D=tt[0]*tt[1]*tt[2]
        b0=u**k-a*u
        if not b0 or not D:continue
        alpha=b0**(p**((-r)%m))
        assert alpha**k==b0
        for t in A[1:]:
            T=t*rho
            if not G(T) or T**k==T:continue
            R=(1-G(T)**k)/G(T)**d
            c=alpha**d*R/a
            assert c**q==c and c!=0
            ee=[x+c/x for x in tt]
            if len(set(ee))<3:continue
            assert {x**q for x in ee}==set(ee)
            w=D/c-u
            C=alpha/G(T)
            U=T**k
            roots={i:C if i is None else C*(U+i)**(k-1) for i in labels}
            assert len(set(roots.values()))==d
            assert all(y**d-b0*y==a*c for y in roots.values())
            assert all(y**q==roots[pi[i]] for i,y in roots.items())
            counts=[]
            for scale in (F.one(),b):
                H=hh[0]*hh[1]+hh[0]*hh[2]+hh[1]*hh[2]
                leading=scale*c/D
                const=scale*u+leading*(u*u+H)
                assert all(scale*x==leading*(l*l+w*l)+const for x,l in zip(ee,hh))
                es=[x*scale for x in ee]
                E=EllipticCurve(F,[0,-sum(es),0,
                            es[0]*es[1]+es[0]*es[2]+es[1]*es[2],
                            -es[0]*es[1]*es[2]])
                theta=(-scale**3/(a**3*D)).sqrt()
                eps=1 if theta**q==theta else -1
                assert theta**q==eps*theta
                pts={}
                for i,Y in roots.items():
                    X=(Y**k-b0)/a+Y
                    for j in range(3):
                        assert X-ee[j]==-(Y-tt[j])**d/(a*tt[j])
                    Y0=theta
                    for t0 in tt:Y0*=(Y-t0)**(d//2)
                    pts[i]=E(scale*X,Y0)
                assert all(E(P[0]**q,P[1]**q)==eps*pts[pi[i]] for i,P in pts.items())
                nonzero=0
                for orbit in cycles:
                    P=2*sum((eps**j)*pts[i] for j,i in enumerate(orbit))
                    assert all(x**q==x for x in P)
                    nonzero+=int(not P.is_zero())
                counts.append((eps,nonzero))
            assert sum(x[0] for x in counts)==0
            print('type %d q=%d k=%d labels=%d even_cycles=%d nonzero=%s'%
                  (typ,q,k,d,len(cycles),sorted(counts)))
            return
    raise AssertionError((p,m,r,typ))


def test_covers(p,m,r,typ):
    q=p**m
    k=p**r
    F=GF(p**(2*m),name='c')
    g=F.multiplicative_generator()
    rho=g**((q+1)//2)
    t=g**(q+1)
    field=[F.zero()]+[t**i for i in range(q-1)]
    H=F.one() if typ==1 else rho
    a=H**(k-1)
    # Curves with a single or three rational roots suffice for this count.
    rows=[]
    for u in field:
        D=u*(u*u-H*H)
        beta=u**k-a*u
        if not D or not beta:continue
        alpha=beta**(p**((-r)%m))
        A=a*D/alpha**(k+1)
        row={x:0 for x in field}
        for x in field:
            T=rho*x
            G=1+(T**k-T)**(k-1)
            if not G or G==1:continue
            w=A*G**(k+1)/(1-G**k)-u
            assert w in row
            row[w]+=1
        rows.append(row)
        if len(rows)==9:break
    assert len(rows)==9 and all(0<=q+1-sum(row.values())<=k*k+1 for row in rows)
    hits=[sum(row[x] for row in rows) for x in field]
    pairs=sum(row[x]*other[x] for x in field for row in rows for other in rows if row is not other)
    assert sum(h*h for h in hits)==pairs+sum(y*y for row in rows for y in row.values())
    print('q=%d k=%d maps=%d covered=%d pairs=%d second_moment=%d'%
          (q,k,len(rows),sum(x>0 for x in hits),pairs,sum(x*x for x in hits)))


def test_map(k):
    F=GF(k,name='m')
    T=PolynomialRing(F,'T').gen()
    G=1+(T**k-T)**(k-1)
    num=1-G**k
    den=G**(k+1)
    assert num.gcd(den).degree()==0
    assert den.degree()==k*(k*k-1) and num.degree()==k*k*(k-1)
    assert G.gcd(G.derivative()).degree()==0
    for V in (T+F.one(),F.multiplicative_generator()*T,1/T):
        J=1+(V**k-V)**(k-1)
        assert den*(1-J**k)==num*J**(k+1)
    deriv=num.derivative()*den-num*den.derivative()
    assert deriv and deriv.gcd((num*den)**2).degree()==deriv.degree()
    print('PGL k=%d degree=%d zero_index=%d pole_index=%d'%
          (k,den.degree(),k*(k-1),k+1))


def worked_example():
    base=GF(25,name='a',modulus=[2,0,1])
    a=base.gen()
    R=PolynomialRing(base,'x')
    F=base.extension(R.gen()**2-a,'z')
    z=F.gen()
    u=F(a)
    assert u*u==3 and z*z==u and z**25==-z
    G=1+(z**5-z)**4
    alpha=2*u
    D=u*(u+1)*(u-1)
    assert G==4 and alpha**5==u**5-u and alpha/G==3*u
    assert alpha**6*(1-G**5)==G**6 and D==2*u
    tt=[u,u+1,u-1]
    ee=[t+1/t for t in tt]
    assert ee==[3*u,4*u+3,4*u+2]
    E=EllipticCurve(F,[0,-sum(ee),0,ee[0]*ee[1]+ee[1]*ee[2]+ee[0]*ee[2],-ee[0]*ee[1]*ee[2]])
    Y=alpha/G*(z**5+1)**4
    assert Y==(u+2)*z+2*u+1
    y=2*z
    for t in tt:y*=(Y-t)**3
    P=E(Y**5-alpha**5+Y,y)
    assert P==E((3*u+3)*z+2*u+2,3*z+u+2)
    assert (2*(P+E(P[0]**25,P[1]**25))).is_zero()
    print('F25 example: two times the trace is zero')


if __name__=='__main__':
    set_random_seed(1912)
    for row in ((5,2,1,1),(5,2,1,2),(7,2,1,1),(7,2,1,2),(7,2,1,3),
                (13,2,1,3),(5,4,2,3),(5,3,2,1),(5,3,2,2),(5,5,3,4)):
        test_table(*row)
    for row in ((5,3,1,1),(5,4,1,2),(7,3,1,1)):
        test_covers(*row)
    for k in (3,5,7,9):
        test_map(k)
    worked_example()
    print('PASS')
