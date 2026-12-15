"""The three root permutations on fixed small Legendre examples."""
from sage.all import GF, EllipticCurve, set_random_seed


def example(p,m,r,kind,a,b):
    q=p**m
    D=p**r+1
    h=2*r//(m & -m)
    J=3 if kind==3 else 1
    N=m*h*J
    F=GF(p**N,name='x')
    g=F.multiplicative_generator()
    t=p**N-1
    assert t%D==0 and t%(q**kind-1)==0
    k0=q**kind-1
    zeta=g**(t//D)
    c=g**(t//k0)
    if m==3:
        if kind==3:e0,e1,e2=c,c**q,c**(q*q)
        elif kind==2:e0,e1,e2=F.zero(),c,c**q
        else:e0,e1,e2=F.zero(),F.one(),c
        assert len({e0,e1,e2})==3
        small={}
    else:
        small={c**j:j for j in range(k0)}
        e=[x for x in list(small)+[F.zero()] if x**3+a*x+b==0]
        assert len(e)==3
        if kind==1:e0,e1,e2=e
        if kind==2:
            e0=next(x for x in e if x**q==x)
            e1=next(x for x in e if x**q!=x)
            e2=e1**q
        if kind==3:
            e0=next(x for x in e if x**q!=x)
            e1=e0**q
            e2=e1**q
        assert len({e0,e1,e2})==3
    alpha=e0-e1
    lam=(e0-e2)/alpha
    def root(y,d):
        if m!=3:return g**((t//k0)*small[y]//d)
        # Fixed small field only. First k0 powers contain all nonzero inputs.
        val=F.one()
        for j in range(k0):
            if val==y: return g**((t//k0)*j//d)
            val*=c
        raise AssertionError
    w=root(alpha,2)
    u=root(lam,D)
    assert u**D==lam and w*w==alpha
    E=EllipticCurve(F,[0,-e0-e1-e2,0,e0*e1+e1*e2+e0*e2,-e0*e1*e2])
    if m==3:assert E.j_invariant()**p!=E.j_invariant()
    L=EllipticCurve(F,[0,1+lam,0,lam,0])
    def pt(z):return L(z,z*(z+1)**(D//2))
    def P(i):return pt(zeta**i*u)
    def phi(Q,b=1):
        if Q.is_zero():return L(0)
        v=q**b
        d=(e0**v-e0)/alpha
        gamma=w**v/w
        return L(d+gamma**2*Q[0]**v,gamma**3*Q[1]**v)
    def orig(Q):
        if Q.is_zero():return E(0)
        return E(alpha*Q[0]+e0,w**3*Q[1])
    # The lift may be changed, but all the coefficients below are fixed here.
    if kind==2:
        b0=-q
        z=u**(-q-1)
        sign=-w**(q-1)/u**(D//2)
    else:
        b0=q**J
        z=u**(q**J-1)
        sign=w**(q**J-1)
    assert sign**2==1
    idx=next(i for i in range(D) if zeta**i==z)
    step=lambda j:(b0*j+idx)%D
    phi_sign=lambda j:int(1 if sign==1 else -1)*((-1)**step(j) if kind==2 else 1)
    if kind==3:
        v=root(1-lam,D)
        assert v**D==1-lam
        xi=u**q*v
        xi2=u**(q*q)*u/v
        C1=w**(q-1)
        C2=w**(q*q-1)
        assert xi**D==1 and xi2**D==-1
        assert C1**2==lam-1 and C2**2==-lam
        def extra(t,b):
            gamma=C1 if b==1 else C2
            root1=xi/t if b==1 else xi2*t/u
            shift=-1 if b==1 else -lam
            def point(j):
                z=zeta**(q**b*j)*root1
                return L(shift+gamma**2*z,gamma**3*z*(1+z)**(D//2))
            return point
    assert pow(b0,h//2,D)==D-1
    short=0
    rows=[]
    used=set()
    for a0 in range(D):
        if a0 in used:continue
        orbit=[]
        j=a0
        while j not in used:
            used.add(j)
            orbit.append(j)
            j=step(j)
        assert j==a0
        if len(orbit)<h:
            short+=len(orbit)
        elif 0 not in orbit and 1 not in orbit:rows.append(orbit)
        if D>10000 and len(rows)>=10:break
    assert short<=2
    assert len(rows)>=3
    num=indep=mapped=alive=0
    for orbit in rows[:4]:
        assert len(orbit)==h
        sg=1
        B=L(0)
        T=L(0)
        top=P(orbit[0])
        for j in orbit:
            g0=P(j)
            assert phi(g0,J)==phi_sign(j)*P(step(j))+(L(0,0) if kind==2 else L(0))
            B+=sg*g0
            if kind==3:
                for b1 in (1,2):
                    ext=extra(v,b1)(j)
                    assert phi(g0,b1)==ext
                    B+=sg*ext
            sg*=phi_sign(j)
            num+=1
        assert sg==1 and phi(top,J*h)==top
        for j in range(J*h):
            T+=phi(top,j)
        assert 2*D*B==2*D*T
        X=orig(2*D*B)
        assert X.is_zero() or (X[0]**q==X[0] and X[1]**q==X[1])
        mapped+=1
        alive+=int(not X.is_zero())
        # Positivity on a support missing a label of either parity.
        for parity in (0,1):
            hits=sum(j%2==parity for j in orbit)
            assert hits<D//2
        if kind==3 and indep==0:
            for b1 in (1,2):
                acc=L(0)
                for i in range(D//2):
                    acc+=extra(v*zeta**(2*i),b1)(orbit[0])
                assert (4*acc).is_zero()
                indep+=1
    if m==3:assert alive>0
    print('p=%d m=%d type=%d D=%d h=%d transitions=%d rational_traces=%d parity_sums=%d'%
          (p,m,kind,D,h,num,mapped,indep))


def find_model(p,m,k):
    for a in range(p):
        for b in range(p):
            if (4*a**3+27*b*b)%p==0:continue
            z=sum((x**3+a*x+b)%p==0 for x in range(p))
            if (z==3 and k==1) or (z==1 and k==2) or (z==0 and k==3):
                return a,b
    raise AssertionError


if __name__=='__main__':
    set_random_seed(181)
    for p,m,r,k in ((5,1,4,1),(5,1,4,2),(5,1,4,3),(7,1,4,1),(7,1,4,2),(7,1,4,3),(5,2,8,1),(5,3,4,1),(5,3,4,2),(5,3,4,3)):
        example(p,m,r,k,*find_model(p,m,k))
    print('PASS')
