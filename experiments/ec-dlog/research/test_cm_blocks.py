"""Index formula, short lattice basis, and serial CM descent on toy inputs.

The finite tests use exhaustive scalar logs only for the final tiny blocks.
"""
from collections import Counter
from math import gcd,isqrt,prod
from sage.all import EllipticCurve,GF,ZZ,matrix,divisors,factor,set_random_seed


def pair_add(z,w,k):
    return z[0]+k*w[0],z[1]+k*w[1]


def dot(z,w):return z[0]*w[0]+z[1]*w[1]


def size(z):return dot(z,z)


def reduced(rows):
    u,v=rows
    if size(u)>size(v):u,v=v,u
    while True:
        j=(2*dot(u,v)+size(u))//(2*size(u))
        v=pair_add(v,u,-j)
        if size(u)<=size(v):
            assert abs(2*dot(u,v))<=size(u)
            return u,v
        u,v=v,u


def basis(T,l,u,v,m):
    L=u*u+T*u*v+l*v*v
    g=gcd(u,v)
    J=gcd(g,m)*gcd(L//g,m)
    D=4*l-T*T
    assert D>0 and L>0
    H=matrix(ZZ,[[m,0],[0,m],[u,v],[-l*v,u+T*v]]).hermite_form(include_zero_rows=False)
    assert abs(H.det())==J
    r,s=reduced([tuple(map(int,w)) for w in H.rows()])
    assert abs(r[0]*s[1]-r[1]*s[0])==J
    h=(-l*r[1],r[0]+T*r[1])
    assert 4*size(r)**2<=6*J*J
    assert 3*size(s)<=4*size(h)<=4*(l*l+T*T+1)*size(r)
    return J,r,s


def check_indices():
    stats=Counter()
    for T,l in [(0,1),(-1,1),(1,2),(1,3),(3,7),(-4,11)]:
        for u in range(-15,16):
            for v in range(0,12):
                if not u and not v:continue
                L=u*u+T*u*v+l*v*v
                g=gcd(u,v)
                for m in sorted(set(map(int,divisors(L)))|{7,18}):
                    J,r,s=basis(T,l,u,v,m)
                    if L%m==0 and (g==1 or gcd(L//m,m)==1):assert J==m
                    stats['indices']+=1
                    stats['larger than m']+=int(J>m)
                    if 1<m and g%m==0 and (L//g**2)%m==0:
                        x=-(u//g)*pow(v//g,-1,m)%m
                        assert (x*x-T*x+l)%m==0
                        stats['roots by common divisor']+=1
    # A composite root without factoring 65 during the actual calculation.
    m=65
    a,b=4,7
    v=-a*pow(b,-1,m)%m
    assert (v*v+1)%m==0
    assert basis(0,1,-v,1,m)[0]==m
    print('arithmetic',dict(sorted(stats.items())),'composite',m,'root',v)


def check_curve(p,A):
    K=GF(p)
    E=EllipticCurve(K,[A,0])
    N=int(E.cardinality())
    a=(p+1-N)//2
    u,v=a-1,isqrt(p-a*a)
    assert a*a+v*v==p
    delta=-K(a)/v
    assert delta**2==-1
    def alpha(P):return E(-P[0],delta*P[1]) if P else E(0)
    def act(w,P):return w[0]*P+w[1]*alpha(P)
    g=gcd(u,v)
    gamma=(u//g,v//g)
    pts=list(E.points())
    assert all(not act((u,v),P) for P in pts)
    stats=Counter()
    def brute(P,Q):
        table={i*P:i for i in range(int(P.order()))}
        return (table[Q],len(table)) if Q in table else None
    def small(P,Q,m,rel,label):
        assert not act(rel,P) and not act(rel,Q) and not m*P and not m*Q
        J,r,s=basis(0,1,*rel,m)
        assert m==J
        c=next((x,y) for x,y in (r,s) if x+y*delta)
        assert not act(c,P) and not act(c,Q)
        stats[label]+=1
        return brute(P,Q)
    def descend(P,Q,mu,solve,tail):
        first=solve(act(mu,P),act(mu,Q))
        if first is None:return None
        x,r=first
        P1=r*P
        Q1=Q-x*P
        assert not act(mu,P1) and not act(mu,Q1)
        second=tail(P1,Q1)
        if second is None:return None
        y,s=second
        return x+r*y,r*s
    def scalar(P,Q,r):
        assert not r*P and not r*Q
        if r==2 or not P:return brute(P,Q)
        if (N//g**2)%r==0:
            z=-gamma[0]*pow(gamma[1],-1,r)%r
            assert (z*z+1)%r==0
            stats['shared root']+=1
        else:z=next((z for z in range(r) if (z*z+1)%r==0),None)
        if z is None:
            h=P.weil_pairing(alpha(P),r)
            k=Q.weil_pairing(alpha(P),r)
            assert h.multiplicative_order()==r
            x=next(i for i in range(r) if h**i==k)
            stats['inert']+=1
            return (x,r) if x*P==Q else None
        return descend(P,Q,(z,1),
           lambda a,b:small(a,b,r,(-z,1),'split first'),
           lambda a,b:small(a,b,r,(z,1),'split second'))
    def iterate(P,Q,L,leaf):
        if not L:
            assert not P and not Q
            return (0,1)
        return descend(P,Q,(prod(L[1:]),0),
           lambda X,Y:leaf(X,Y,L[0]),lambda X,Y:iterate(X,Y,L[1:],leaf))
    def factors(n):return [int(r) for r,e in factor(n) for _ in range(int(e))]
    def solve(P,Q):
        return descend(P,Q,gamma,
          lambda X,Y:iterate(X,Y,factors(g),scalar),
          lambda X,Y:iterate(X,Y,factors(N//g**2),
                               lambda U,V,r:small(U,V,r,gamma,'primitive')))
    P0=max(pts,key=lambda P:int(P.order()))
    for P in [P0,pts[0],pts[len(pts)//3],2*P0,3*P0,5*P0]:
        for Q in [j*P for j in [0,1,2,-3,7]]+pts[::max(1,N//6)]:
            ans=solve(P,Q)
            assert ans==brute(P,Q)
            stats['no' if ans is None else 'yes']+=1
    print('p',p,'N',N,'g',g,'gamma norm',N//g**2,dict(sorted(stats.items())))
    return stats


if __name__=='__main__':
    set_random_seed(401)
    check_indices()
    acc=Counter()
    for p,A in [(13,7),(37,1),(41,6),(73,5),(101,1),(181,2),(241,7),(421,2),(521,2)]:
        acc.update(check_curve(p,A))
    assert acc['no'] and acc['inert'] and acc['shared root'] and acc['split second']
    print('total',dict(sorted(acc.items())))
    print('PASS')
