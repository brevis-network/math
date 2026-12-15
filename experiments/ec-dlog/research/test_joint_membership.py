"""Projective tests for a system of simultaneous linear equations on small groups.

All torsion in these fixed cases is rational. The implementation compares net
identities to direct enumeration, including systems with dependent generators.
"""
from itertools import product
from math import prod,gcd
from functools import lru_cache
from sage.all import GF,EllipticCurve,matrix,set_random_seed
from test_kernel_oracle import rank_two

DATA=[(7,0,2,(0,3),(3,1),3,(1,2,2)),(31,0,11,(2,9),(3,10),5,(3,4)),
      (43,0,3,(1,2),(2,21),7,(2,3,6)),(73,0,2,(1,21),(5,28),9,(4,4,7)),
      (157,0,15,(1,4),(3,55),13,(5,12))]


def evaluate(row,verbose=True):
    p,A,B,s,t,M,a=row
    F=GF(p)
    E=EllipticCurve(F,[A,B])
    P,Q=E(*s),E(*t)
    assert P.order()==Q.order()==M and Q not in [i*P for i in range(M)]
    assert len({i*P+j*Q for i,j in product(range(M),repeat=2)})==M*M
    assert gcd(*a)==1 and sum(c*c for c in a)==M*M
    W=rank_two(P[0],P[1],Q[0],Q[1],F(A),F(B))
    @lru_cache(None)
    def X(i,j):
        return P[0]*W(i,j)**2-W(i-1,j)*W(i+1,j)
    @lru_cache(None)
    def block(i,j):
        v=W(i,j)
        x=X(i,j)
        return (v**4,x*v**2,x**2,W(2*i,2*j))
    x1,x2,x3=X(M,0),X(0,M),X(M,M)
    assert x1 and x2 and x3
    def vector(i,j):
        z=X(M*i,M*j)
        assert z==x1**(i*i-i*j)*x2**(j*j-i*j)*x3**(i*j)
        blocks=[block(i*b,j*b) for b in a]
        return [prod(t)/z**2 for t in product(*blocks)]
    vectors={}
    for i,j in product(range(M),repeat=2):
        u=vector(i,j)
        assert u==vector(i-M,j+M)
        assert any(u)
        vectors[i,j]=u
    if verbose:print("normalized",p,M,a,"vectors",len(vectors),len(u),flush=True)
    return F,vectors


def run(row):
    F,vectors=evaluate(row)
    p,A,B,s,t,M,a=row
    o=(0,0,0,0)
    def add(x,y):return tuple((i+j)%M for i,j in zip(x,y))
    def mul(j,x):return tuple((j*i)%M for i in x)
    def span(columns):
        L=[o]
        for z in columns:
            L=[add(x,mul(j,z)) for x in L for j in range(M)]
        return L
    def projected(x,L):
        points=[add(x,k) for k in L]
        left=matrix(F,[vectors[u,v] for u,v,w,k in points])
        right=matrix(F,[vectors[w,k] for u,v,w,k in points])
        A=left.transpose()*right
        assert not A.is_zero()
        return A/next(t for t in A.list() if t)
    counts=[0]*4
    cols=[[(1,0,0,1)],[(1,0,2,0)],[(1,0,0,0),(0,1,0,0)],
          [(1,0,0,1),(0,1,1,1)],[(1,0,0,1),(2,0,0,2)]]
    if M==9:cols += [[(3,0,0,3)],[(3,0,0,3),(1,3,0,1)]]
    for generators in cols:
        L=span(generators)
        K=set(L)
        O=projected(o,L)
        tests=sorted(K)[:6]+[(1,1,1,1),(0,1,0,0),(1,0,0,0),(0,0,1,0),(2,1,2,1)]
        if len(generators)==1:
            tests+=sorted(x for x in product(range(M),repeat=4)
                          if x[:2] in {y[:2] for y in K} and x[2:] in {y[2:] for y in K}
                          and x not in K)[:5]
        for x in tests:
            flag=projected(x,L)==O
            assert flag==(x in K)
            counts[0 if flag else 1]+=1
            counts[2]+=int(not flag and x[:2] in {y[:2] for y in K} and x[2:] in {y[2:] for y in K})
            counts[3]+=int(len(L)!=len(K))
    print("systems",len(cols),"M",M,"yes, no, separately yes only, dependent",counts,flush=True)
    return counts


if __name__=='__main__':
    set_random_seed(240944)
    checks=[run(row) for row in DATA]
    print("total",tuple(map(sum,zip(*checks))))
    print("PASS")
