"""Tiny independent counts for the two-pole parameter search and the 2-adic recurrence."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from sage.all import GF, PolynomialRing, matrix, vector, set_random_seed


def lifted_count(f,k,st):
    """Constant coefficient lifts in F2, or the basis 1,a with a^2+a+1=0 in F4."""
    s=int(k.degree())
    q=2**s
    v=f.parent().ngens()
    P=s*v+1
    modulus=2**P
    n0=(0,)*v
    z=(0,0)
    one=(1,0)
    def add(x,y):
        return ((x[0]+y[0])%modulus,(x[1]+y[1])%modulus)
    @lru_cache(None)
    def mul(x,y):
        a,b=x
        c,d=y
        return ((a*c-b*d)%modulus,(a*d+b*c-b*d)%modulus)
    def scale(x,n):return ((n*x[0])%modulus,(n*x[1])%modulus)
    def lift(x):
        if x in (0,1):return (int(x),0)
        assert s==2 and k.gen()**2+k.gen()+1==0
        return (int(x+k.gen()),1)
    F={tuple(int(t) for t in e):lift(a) for e,a in f.dict().items()}
    def plus(a,b):return tuple(x+y for x,y in zip(a,b))
    def times(A,B):
        D={}
        for m,c in A.items():
            for n,d in B.items():
                k0=plus(m,n)
                D[k0]=add(D.get(k0,z),mul(c,d))
        return {m:c for m,c in D.items() if c!=z}
    @lru_cache(None)
    def layer(l):
        if not l:return F
        return {m:mul(c,c) for m,c in layer(l-1).items()}
    @lru_cache(None)
    def cross(l):
        D={}
        for m,c in layer(l).items():
            for n,d in layer(l).items():
                if n>=m:continue
                j=plus(n,m)
                D[j]=add(D.get(j,z),mul(c,d))
        return D
    @lru_cache(None)
    def pieces(l,eps,j):
        if eps:return times(layer(l),pieces(l,0,j))
        if not j:return {n0:one}
        return times(pieces(l,0,j-1),cross(l))
    deg=max(1,int(f.total_degree()))
    @lru_cache(None)
    def coef(l,b,a):
        if b==0:return one if a==n0 else z
        if sum(a)>deg*b:return z
        h,eps=divmod(b,2)
        out=z
        for i in range(min(h,P-1)+1):
            scale0=(comb(h,i)<<i)%modulus
            if not scale0:continue
            for mon,c0 in pieces(l,eps,i).items():
                dif=tuple(x-y for x,y in zip(a,mon))
                if min(dif)<0 or any(d%2 for d in dif):continue
                c1=coef(l+1,h-i,tuple(d//2 for d in dif))
                out=add(out,scale(mul(c0,c1),scale0))
        return out
    def indices(j,n):
        if n==0:
            yield ()
        else:
            for i in range(j+1):
                for r in indices(j-i,n-1):yield (i,)+r
    ans=z
    power_weights=Counter()
    for j in range(P):
        for i in range(2*P-j):
            power_weights[i+j]+=comb(2*P-1,j)*comb(2*P-1-j,i)*(-1)**i
    for j,c0 in power_weights.items():
        if c0%modulus==0:continue
        for w in indices(j*deg,v):
            a=tuple((q-1)*j for j in w)
            c1=coef(0,j*(q-1),a)
            m=w.count(0)
            ans=add(ans,scale(c1,c0*(q**m)*(q-1)**(v-m)))
    assert ans[1]==0 and ans[0]<=q**v
    st['states']+=coef.cache_info().currsize
    st['even']+=int(ans[0]>0 and ans[0]%2==0)
    st['counts']+=1
    return ans[0]


def count_checks(st):
    for s in (1,2,3,4,7):
        k=GF(2**s,'a')
        R=PolynomialRing(k,names=('x','y'))
        x,y=R.gens()
        polys=[x*y,x*x+x+y,y*y+y+x*x+x] if s<=3 else [x*y]
        if s==2:polys.extend([k.gen()*x*y+y+x**2+k.gen()+1,k.gen()*x+x*y+k.gen()**2*y])
        for f in polys:
            n=lifted_count(f,k,st)
            assert n==sum(not f(a,b) for a,b in product(k,repeat=2))
    k=GF(2)
    L=GF(4,'a')
    R=PolynomialRing(k,names=('x','y'))
    x,y=R.gens()
    # Both elements are multiples of the first basis vector over F2.
    for b in [L.gen(),L.gen()**2,L(1)]:
        T=R.change_ring(L)
        u,v=T.gens()
        for c in (L(1),L.gen()):
            norm=(b*u*v-c)*(b**2*u*v-c**2)
            f=R({a:k(t) for a,t in norm.dict().items()})
            assert lifted_count(f,k,st)==sum(b*i*j==c for i,j in product(k,repeat=2))
            st['norm']+=1


def orbit_checks(s,d,st):
    k=GF(2)
    V=PolynomialRing(k,'x')
    X=V.gen()
    K=GF(2**(s*d),'a')
    q=2**s
    polys=[]
    for j in range(d+1):
        for w in product((0,1),repeat=j):
            f=V(list(w)+[1])
            if not ((X**d+1)%f):polys.append(f)
    def orbit(a):
        return [a**(q**i) for i in range(d)]
    def rank(pairs):
        return int(matrix(k,[vector(k,a._vector_()).concatenate(vector(k,b._vector_())) for a,b in pairs]).rank())
    def vanish(f,a):
        return not sum((v for t,v in zip(f.list(),orbit(a)) if t),K.zero()) if f.degree()<d else True
    fields={g:[a for a in K if a and vanish(g,a)] for g in polys}
    for f,vals in fields.items():
        assert len(vals)==q**f.degree()-1
    orders={f:next(j for j in range(1,d+1) if not ((X**j+1)%f)) for f in polys}
    counts={g:Counter(a*b for a,b in product(vals,repeat=2)) for g,vals in fields.items()}
    for c in K:
        if not c:continue
        exact={}
        for g in polys:
            exact[g]=counts[g][c]-sum(n for f,n in exact.items() if not g%f)
            assert exact[g]>=0
        chart=Counter()
        for a in K:
            if not a:continue
            p=list(zip(orbit(a),orbit(c/a)))
            w=rank(p)
            ell=len(set(p))
            chart[ell,w]+=1
            assert rank(list(zip(orbit(c),[K(0)]*d)))<=w*(w+1)//2
        for h in range(1,d+1):
            n=sum(n for f,n in exact.items() if f.degree()<=h and orders[f]==d)
            assert n==sum(n for (j,w),n in chart.items() if j==d and w<=h)
            st['cases']+=1
            st['nonzero']+=int(n>0)
    st['systems']+=1


def main():
    set_random_seed(61719)
    st=Counter()
    count_checks(st)
    for s,d in [(1,3),(1,4),(1,5),(1,6),(2,2),(2,3),(3,2)]:
        orbit_checks(s,d,st)
    print('Lifted equations={counts}, positive even counts={even}, norm equations={norm}, coefficient states={states}.'.format(**st))
    print('Orbit systems={systems}, coefficient and rank bounds={cases}, feasible={nonzero}.'.format(**st))
    print('PASS')


if __name__=='__main__':main()
