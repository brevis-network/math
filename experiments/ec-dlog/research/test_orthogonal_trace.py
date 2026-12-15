"""Trace on products of four sections, transversal jets, and lattice paths."""
from math import gcd,prod
from functools import reduce
from itertools import product
from operator import xor
from sage.all import GF,PolynomialRing,EllipticCurve,matrix,vector,set_random_seed
from test_theta_projection import divs
from test_kernel_oracle import normalizer


def run(data,a):
    p,A,B,x,y,M=data
    assert sum(i*i for i in a)==M and gcd(*a)==1 and M%p
    R=PolynomialRing(GF(p),'x')
    X=R.gen()
    f=X**3+A*X+B
    d=max(g.degree() for g,m in f.factor())
    F=GF(p**(2*d),'z')
    E=EllipticCurve(F,[A,B])
    P=E(x,y)
    assert P.order()==M
    roots=sorted(f.change_ring(F).roots(multiplicities=False),key=str)
    H=[j*P for j in range(M)]
    psi=divs(F(x),F(y),F(A),F(B))
    g=normalizer(P,A,B,M)
    zeta=[F(0),F(0)]
    for j in range(1,M-1):
        l=(3*F(x)**2+A)/(2*F(y)) if j==1 else (H[j][1]-y)/(H[j][0]-x)
        zeta.append(zeta[-1]-l)
    zeta=[v-j*zeta[-1]/M for j,v in enumerate(zeta)]
    assert all(zeta[j]==-zeta[-j] for j in range(M))
    # Tabulate each g_U(2t) and d/dt in a frame without choosing an M-th
    # root of the period multiplier. Scalar exponents are restored jointly.
    S=PolynomialRing(F,'e')
    L=S.quotient(S.gen()**2,'e')
    e=L.gen()
    def J(i):
        j=i%M
        if j==0:
            u=i//M
            return g**(M*u*u)*e
        return (psi(i) if i>=0 else -psi(-i))*(1+e*zeta[j])
    vals={}
    for t in sorted({j*i for i in a for j in range(M)}):
        v=J(t)
        h=F(x)*v*v-J(t+1)*J(t-1)
        vals[t,0]=(J(2*t).lift()[0],2*J(2*t).lift()[1])
        for k,u in enumerate(roots,1):
            f2=((h-u*v**2)**2-(3*u**2+A)*v**4).lift()
            vals[t,k]=f2[0],f2[1]
        for k in range(4):
            q=t//M
            r=t%M
            if r not in {j*i for i in a for j in range(M)}:continue
            if (r,k) not in vals:continue
            assert all(vals[t,k][m]==g**(4*(2*q*r+M*q*q))*vals[r,k][m]
                       for m in range(2))
    n=len(a)
    rows=[]
    transverse=[]
    for U in product(range(4),repeat=n):
        if U.count(0)%2==0:continue
        total=F.zero()
        grad=[F.zero()]*n
        for j in range(M):
            w=g**(-4*j*j)
            terms=[vals[i*j,u] for i,u in zip(a,U)]
            total+=w*prod(t[0] for t in terms)
            for l in range(n):
                grad[l]+=w*prod(t[int(k==l)] for k,t in enumerate(terms))
        assert total==0
        c=vector(F,grad)
        rows.append(c)
        contracted=sum(F(u)*v for u,v in zip(a,c))
        if reduce(xor,(u for i,u in zip(a,U) if i%2),0)==0:
            assert all(c[i]*a[j]==c[j]*a[i] for i in range(n) for j in range(n))
        else:
            assert contracted==0
            transverse.append(c)
    rr=matrix(F,rows).rank()
    rt=matrix(F,transverse).rank()
    assert (rr,rt)==(n,n-1)
    count=0
    for j in range(n):
        b=[-u*a[j] for u in a]
        b[j]+=M
        assert sum(u*v for u,v in zip(b,a))==0
        assert all((v+u*a[j])%M==0 for u,v in zip(a,b))
        if any(v%p for v in b):
            assert any(c.dot_product(vector(F,b)) for c in transverse)
            count+=1
    print("p",p,"M",M,"a",a,"rows, rank, transverse rank, tests",len(rows),rr,rt,count,flush=True)
    return len(rows),count


def paths():
    verified=0
    for a in [(1,2),(1,2,2),(1,2,4,4),(1,3,3),(1,1,5),(1,1,2,3)]:
        M=sum(i*i for i in a)
        for t in range(M):
            for u in product(range(-3,4),repeat=len(a)-1):
                v=[M*r+t*s for r,s in zip(u,a[1:])]
                b=[-sum(x*y for x,y in zip(a[1:],v))]+v
                assert b[0]%M==t
                if not any(v):continue
                # Decompose b in the short basis e_i-a_i e_0.
                q=sum(x*x for x in b)
                e=[(x-k*b[0]) for k,x in zip(a[1:],v)]
                assert all(r%M==0 for r in e)
                assert sum(c*z for c,z in zip(v,e))==q
                assert any(c*z>0 and q*(1+k*k)>=M*M for c,k,z in zip(v,a[1:],e))
                verified+=1
    print("orthogonal paths",verified)


if __name__=='__main__':
    set_random_seed(32018)
    fixtures=[
      ((113,3,6,39,2,5),(1,2)),((31,2,25,0,5,37),(1,6)),
      ((31,2,25,0,5,37),(1,2,4,4)),((19,0,5,1,5,9),(1,2,2)),
      ((31,1,18,10,6,15),(1,1,2,3)),((37,1,15,2,5,27),(1,1,5)),
      ((7,3,2,0,3,9),(1,2,2)),((5,2,1,0,1,7),(1,1,1,2)),
      ((59,2,25,0,5,61),(3,4,6)),((101,1,2,4,26,25),(3,4)),
      ((43,1,9,0,3,19),(1,3,3)),((41,0,1,1,17,21),(1,2,4))]
    D=[run(*t) for t in fixtures]
    print("total",tuple(map(sum,zip(*D))))
    paths()
    print("PASS")
