"""Enumerate the level-four reflection test on fixed small elliptic groups."""
from functools import lru_cache,reduce
from itertools import product,combinations_with_replacement
from random import Random
from math import gcd,isqrt,prod
from operator import xor
from sage.all import GF,EllipticCurve,PolynomialRing,set_random_seed
from test_kernel_oracle import normalizer
from test_periodic_probes import sequence


def norm_vector(M):
    for length in range(2,6):
        for v in combinations_with_replacement(range(1,isqrt(M)+1),length):
            if v[0]==1 and sum(i*i for i in v)==M:return v
    raise AssertionError(M)


def short_basis(M,B):
    powers=[1]
    rest=M-1
    while rest>=(B*powers[-1])**2:
        powers.append(powers[-1]*B)
        rest-=powers[-1]**2
    a=powers[:]
    coeff=[(i-1,B) for i in range(1,len(a))]
    for i,w in enumerate(powers):
        rest,digit=divmod(rest,B*B)
        v=() if digit==0 else norm_vector(digit+1)[1:]
        for u in v:
            a.append(u*w)
            coeff.append((i,u))
    assert not rest
    basis=[]
    for i,(j,t) in enumerate(coeff,1):
        v=[0]*len(a)
        v[j]=t
        v[i]=-1
        basis.append(tuple(v))
    assert sum(e*e for e in a)==M and len(basis)==len(a)-1
    assert all(sum(x*y for x,y in zip(a,v))==0 for v in basis)
    assert all(sum(x*x for x in v)<=B*B+1 for v in basis)
    return tuple(a),basis


def run(row,D,digit=0):
    p,A,B,x,y,r=row
    M=r*D
    assert r%2 and M%p
    if digit:
        a,basis=short_basis(M,digit)
    else:
        a=(1,isqrt(M-1)) if isqrt(M-1)**2==M-1 else norm_vector(M)
        basis=[]
        for i,z in enumerate(a[1:],1):
            u=[0]*len(a)
            u[i]=-1
            u[0]=z
            basis.append(tuple(u))
    n=len(a)
    assert n<=13
    S=PolynomialRing(GF(p),'X')
    X=S.gen()
    f=X**3+A*X+B
    d=max(k.degree() for k,_ in f.factor())
    K=GF(p**d,'z')
    roots=sorted(f.change_ring(K).roots(multiplicities=False),key=str)
    E=EllipticCurve(K,[A,B])
    P=E(x,y)
    assert P.order()==r
    h=normalizer(P,K(A),K(B),M)
    assert h==normalizer(P,K(A),K(B),r)**D
    W=sequence(A,B,x,y,p)
    @lru_cache(None)
    def block(t):
        w=K(W(t))
        z=P[0]*w*w-K(W(t-1))*K(W(t+1))
        return [K(W(2*t))]+[(z-e*w*w)**2-(3*e*e+A)*w**4 for e in roots]
    def admissible():
        # The tests are deterministic. Try a small fixed ordering of labels
        # before the product ordering to break repeated equal columns.
        initial=[]
        rng=Random(M)
        if n>=6:
            for _ in range(48):
                v=tuple(rng.randrange(4) for _ in range(n-1))
                if v in initial:continue
                initial.append(v)
                yield (reduce(xor,(u for t,u in zip(a[1:],v) if t%2),0),)+v
        for v in product(range(4),repeat=n-1):
            if v in initial:continue
            yield (reduce(xor,(u for t,u in zip(a[1:],v) if t%2),0),)+v
    weights=[h**(-4*j*j) for j in range(M)]
    def trace(v,U):
        return sum(weights[j]*prod(block(j*b+c)[u] for u,b,c in zip(U,a,v)) for j in range(M))
    rows=0
    def bad(v):
        nonlocal rows
        for U in admissible():
            rows+=1
            if trace(v,U):return True
        return False
    at0=bad((0,)*n)
    on_curve=[bad(u) for u in basis]
    enough=4*r>max(sum(i*i for i in v) for v in basis)
    if D==1 or enough:
        assert (not at0 and not any(on_curve))==(D==1)
    # On small groups the first-point shortcut may have too few translates.
    # We compare it with the full test when at least one of the shifts works.
    assert D==1 or at0 or any(on_curve) or not enough
    print("p",p,"r",r,"M",M,"a",a,"at zero",int(at0),"at steps",
          ''.join('1' if k else '0' for k in on_curve),"large",int(enough),
          "rows",rows,flush=True)
    return rows,int(D==1),int(at0),int(not at0 and any(on_curve)),int(D!=1 and enough)


if __name__=='__main__':
    set_random_seed(8774)
    data=[(113,3,6,39,2,5),(31,2,25,0,5,37),(19,0,5,1,5,9),
          (31,1,18,10,6,15),(37,1,15,2,5,27),(7,3,2,0,3,9),
          (5,2,1,0,1,7),(59,2,25,0,5,61),(101,1,2,4,26,25),
          (43,1,9,0,3,19),(41,0,1,1,17,21)]
    checks=[]
    for row in data:
        for j in [1,3,5,7]:
            if row[0]==j:continue
            checks.append(run(row,j))
    for row in data:
        for j in [1,3,5]:
            if row[0]==j:continue
            a1,w=short_basis(j*row[-1],2)
            if len(a1)>6 or (len(a1)>=5 and j==1):continue
            checks.append(run(row,j,2))
    for row in [(47,5,8,0,14,53),(59,1,46,0,20,53)]:
        checks.append(run(row,17))
    for row in [(47,5,8,0,14,53),(67,1,3,6,15,65),(103,3,19,0,15,101),
                (131,1,9,0,3,137),(227,1,138,6,70,229)]:
        for j in [3,5]:
            checks.append(run(row,j,3))
    print("checks",len(checks),"totals",tuple(map(sum,zip(*checks))))
    print("PASS")
