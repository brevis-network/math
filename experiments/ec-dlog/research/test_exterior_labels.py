"""Separate the parameter field and label field in the three cubic cases."""
from math import gcd
from sage.all import GF, matrix, PolynomialRing, EllipticCurve, set_random_seed
from test_trace_pencil import act, norm_frame


def table_data(p,h,e,J):
    assert e%2==1 and gcd(e,h)==1
    k=p**e
    q=p**h
    L=GF(q**(2*J*e),name='z')
    g=L.multiplicative_generator()
    def generator(size):
        return g**((L.order()-1)//(size-1))
    gen=generator(k)
    labels=[None,L.zero()]+[gen**i for i in range(k-1)]
    assert len(set(labels))==k+1 and k**(J*h)==q**(J*e)
    return k,q,L,labels,generator


def check_points(q,L,degree,roots,xs,twist,mark):
    counts=[]
    zero_transfers=0
    support=set(xs)
    for u in (L.one(),twist):
        a,b,c=[u*t for t in roots]
        E=EllipticCurve(L,[0,-(a+b+c),0,a*b+b*c+c*a,-a*b*c])
        assert all(v**q==v for v in E.a_invariants())
        good=0
        for x in xs:
            X=u*x
            w=(X-a)*(X-b)*(X-c)
            assert w and w.is_square()
            y=w.sqrt()
            P=E(X,y)
            P0=P
            S=E(0)
            for j in range(degree):
                if j%mark==0:assert P[0]/u in support
                S+=P
                P=E(P[0]**q,P[1]**q)
            assert P==P0
            assert all(v**q==v for v in S)
            assert sum((E(P0[0]**(q**i),P0[1]**(q**i)) for i in range(degree)),E(0))==S
            good+=int(not S.is_zero())
            zero_transfers+=int(S.is_zero())
        counts.append(good)
    assert zero_transfers+sum(counts)==2*len(xs)
    return counts


def cross(p,h,e,J):
    k,q,L,labels,gen=table_data(p,h,e,J)
    c=gen(q**J)
    rho=gen(q**(2*J))**((q**J+1)//2)
    eta=gen(p**2)**((p+1)//2)
    assert rho**(q**J)==-rho and eta**k==-eta
    m=J*h
    a=c if J==2 else L.one()
    lam=c**(q-1) if J==2 else c
    assert lam**(q**e)==lam**q
    D=matrix(L,[[-1,0],[0,1]])
    for j in range(1,170):
        u=rho*c**j
        us=[u**(k**r) for r in range(2*m)]
        if len(set(us))!=2*m or us[m]!=-u:continue
        dif=[us[(i+1)%(2*m)]-us[i] for i in range(2*m)]
        def N(i):
            l=dif[i%m]
            z=lam**(k**i)
            return matrix(L,[[z*l,-z*l*l],[1-z,z*l]])
        def rel(i):
            x,y,z=dif[i-1:i+2] if i else (dif[-1],dif[0],dif[1])
            return -x*z/((x+y)*(z+y))
        A=eta*D
        for i in reversed(range(m)):A*=N(i)
        disc=A.trace()**2-4*A.det()
        assert A.trace()**p==A.trace() and disc**p==disc
        if not disc or disc**((p-1)//2)!=1 or not A[1,0]:continue
        if J==2 and (lam*rel(h)==lam**q*rel(0) or rel(0)*lam**q==rel(h)):continue
        w=(A.trace()+disc.sqrt()-2*A[1,1])/(2*A[1,0])
        v=w+u
        if not v or v in us:continue
        assert v**(q**J)==-v
        assert (v-u)*(v**k-u**k)==lam*(v-u**k)*(v**k-u)
        C=-(v-u)/(v-u**k)
        X={i:a*(C if i is None else C*(i-u**k)/(i-u)) for i in labels}
        assert len(set(X.values()))==k+1
        for i,x in X.items():
            assert x**(q**J)==X[None if i is None else -(i**(q**J))]
        vs=[v**(k**r) for r in range(2*m)]
        br=[{us[i],vs[i],us[(i+1)%(2*m)],vs[(i+1)%(2*m)]} for i in range(2*m)]
        assert matrix(GF(2),[[int(x in r) for x in us] for r in br]).rank()==2*m-1
        totals=check_points(q,L,2*J*e,[0,-a,-a*lam],list(X.values()),gen(q),J)
        print('cross p=%d h=%d e=%d J=%d labels=%d rank=%d nonzero=%s'%
              (p,h,e,J,k+1,2*m-1,totals))
        return
    raise AssertionError((p,h,e,J))


def cyclic(p,h,e):
    assert (p%4==1 or h%2) and e%3==0
    k,q,L,labels,gen=table_data(p,h,e,1)
    U=matrix(L,[[0,1],[-1,1]])
    I={L.zero(),L.one(),None}
    g=gen(q**3)
    b=gen(q)
    for seed in (g,g**2,g+g**2):
        roots=[seed**(q**i) for i in range(3)]
        H=norm_frame(L,*roots)
        lam=(roots[0]-roots[2])/(roots[1]-roots[2])
        for i in range(1,130):
            a=act(H,b**i)
            if a is None or a**k==a:continue
            den=lam*a*a-(1-a)**2
            if not den:continue
            A=lam*a*a/den
            l=a-A
            if A**k==A or not l:continue
            N=matrix(L,[[A,a*a-2*a*A],[1,-A]])/l
            assert N.apply_map(lambda x:x**q)==U.inverse()*N*U
            W=matrix(L,[[1,-A+l],[1,-A-l]])
            y0,y1=[act(W,j) for j in (L.zero(),L.one())]
            shift=(roots[1]-roots[2])/(y1**2-1)
            V=roots[2]-shift
            assert V+shift*y0**2==roots[0]
            ns=[N.apply_map(lambda x:x**(k**i)) for i in range(2*h+1)]
            B=matrix.identity(L,2)
            sets=[]
            for i in range(2*h):
                sets.append({act(B.inverse(),t) for t in I})
                B=ns[i+1]*B
                if i==h-1:P=U**e*B
            assert P.trace()**p==P.trace()
            if P.trace() or len(set.union(*sets))!=6*h:continue
            assert P*P==(-P.det())*matrix.identity(L,2)
            br=[sets[i]|sets[i-1] for i in range(2*h)]
            assert matrix(GF(2),[[int(x in r) for x in set.union(*sets)] for r in br]).rank()==2*h-1
            R=PolynomialRing(L,'x')
            x=R.gen()
            zs=((x**k-A**k)*(x-A**k)-l**(2*k)).roots(multiplicities=False)
            assert len(zs)==k+1
            mat=norm_frame(L,*zs[:3]).inverse()
            assert {act(mat,t) for t in labels}==set(zs)
            def trans(z):
                return V+shift*act(W,z)**2
            X=[trans(z) for z in zs]
            assert sum(act(P,z)==z for z in zs)==2
            zone=set(zs)
            for z,u in zip(zs,X):
                assert act(U**e,z**(q**e))==act(P,z)
                assert act(U,z**q) in zone and u**q==trans(act(U,z**q))
            totals=check_points(q,L,2*e,roots,X,b,1)
            print('cyclic p=%d h=%d e=%d labels=%d rank=%d nonzero=%s'%
                  (p,h,e,k+1,2*h-1,totals))
            return
    raise AssertionError((p,h,e))


if __name__=='__main__':
    set_random_seed(32698)
    for row in ((5,5,3,1),(5,5,3,2),(7,4,3,1),(7,5,3,2)):
        cross(*row)
    for row in ((5,4,3),(5,5,3),(7,5,3)):
        cyclic(*row)
    print('PASS')
