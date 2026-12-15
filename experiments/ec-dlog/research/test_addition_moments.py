"""Complete addition tensors, ordered subset moments and sparse zero tests on fixed tiny models."""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from sage.all import GF, PolynomialRing, EllipticCurve, matrix, prod, set_random_seed


def build(E):
    k=E.base_field()
    a1,a2,a3,a4,a6=E.a_invariants()
    R=PolynomialRing(k,names=('y','v','x','u'),order='lex')
    y,v,x,u=R.gens()
    def equation(x,y):
        return y*y+(a1*x+a3)*y-x**3-a2*x*x-a4*x-a6
    gb=[equation(x,y),equation(u,v)]
    S=PolynomialRing(k,names=('X','Y','Z','J','K','L','T'))
    X,Y,Z,J,K,L,T=S.gens()
    gap=x-u
    def numer(v2):
        a=y-v2
        b=a*a+a1*a*gap-(a2+x+u)*gap**2
        c=-(a+a1*gap)*b-(y*gap-a*x+a3*gap)*gap**2
        return (b*gap,c,gap**3)
    def mon(X,Y,Z):
        return {(0,0):Z**2,(1,0):X*Z,(0,1):Y*Z,(2,0):X**2,(1,1):X*Y,
                (3,0):Y**2+a1*X*Y+a3*Y*Z-a2*X**2-a4*X*Z-a6*Z**2}
    left,right=mon(X,Y,Z),mon(J,K,L)
    B=[]
    for f in numer(v):
        row=[]
        for g in numer(-v-a1*u-a3):
            det=(f*g).reduce(gb)
            quot,rem=det.quo_rem(gap**3)
            assert not rem and quot*gap**3==det
            poly=sum(c*left[i,a]*right[j,b] for (a,b,i,j),c in quot.dict().items())
            assert poly and all(sum(e[:3])==sum(e[3:6])==2 for e in poly.dict())
            row.append(poly)
        B.append(row)
    return B,tuple(row[0]+T*row[1]+T*T*row[2] for row in B)


def check_outer(E,points,B,st):
    k=E.base_field()
    for P,Q in product(points,repeat=2):
        v=tuple(P)+tuple(Q)+(k(0),)
        got=matrix(k,[[f(*v) for f in row] for row in B])
        plus,minus=P+Q,P-Q
        expected=matrix(k,3,3,lambda i,j:plus[i]*minus[j])
        first=next(i for i,x in enumerate(expected.list()) if x)
        scale=got.list()[first]/expected.list()[first]
        assert scale and got==scale*expected
        st['original']+=not P or not Q
        st['equal']+=P==Q
        st['opp']+=P==-Q
        st['matrix']+=1


def degree(h):
    return [(a,b,h-a-b) for a in range(h+1) for b in range(h-a+1)]


def mono(C,e):
    return prod(c**u for c,u in zip(C,e))


def check_dp(E,points,A,st):
    k=E.base_field()
    R=PolynomialRing(k,'T')
    t=R.gen()
    table=points[:5]+[E(0),-points[1]]
    n=len(table)
    weights=[k.gen()**(2*j+1) for j in range(n)]
    leaves=[tuple(R(x) for x in P) for P in table]
    def add(U,V):
        return tuple(f(*(U+V+(t,))) for f in A)
    def tree(I):
        if len(I)==1:return leaves[I[0]]
        m=len(I)//2
        return add(tree(I[:m]),tree(I[m:]))
    @lru_cache(None)
    def transition(e):
        dic={}
        for powers,c in mono(A,e).dict().items():
            u,v=tuple(powers[:3]),tuple(powers[3:6])
            assert sum(u)==sum(v)==2*sum(e)
            dic[u,v]=dic.get((u,v),R(0))+c*t**powers[6]
        return list(dic.items())
    @lru_cache(None)
    def dp(d,h):
        if d==1:
            return {(i,i):{e:weights[i]*mono(C,e) for e in degree(h)}
                    for i,C in enumerate(leaves)}
        L=dp(d//2,2*h)
        M=dp(d-d//2,2*h)
        out={}
        for (i,r),f in L.items():
            for (s,j),g in M.items():
                if r>=s:continue
                dest=out.setdefault((i,j),{e:R.zero() for e in degree(h)})
                for e in dest:
                    dest[e]+=sum(c*f[u]*g[v] for (u,v),c in transition(e))
        return out
    for d,h in [(2,2),(3,1),(4,1)]:
        got=dp(d,h)
        expected={}
        for I in combinations(range(n),d):
            C=tree(I)
            S=sum((table[i] for i in I),E(0))
            pivot=next(j for j in range(3) if S[j])
            scale=C[pivot]/R(S[pivot])
            assert scale and all(C[j]==scale*S[j] for j in range(3))
            wt=prod(weights[i] for i in I)
            row=expected.setdefault((I[0],I[-1]),{e:R.zero() for e in degree(h)})
            for e in row:row[e]+=wt*mono(C,e)
            q=int(k.cardinality())
            test=C[1]**q-C[1]*C[2]**(q-1)
            assert bool(test)==(not S)
            st['hits']+=not S
            st['trees']+=1
        assert got==expected
        st['states']+=len(got)
        st['moments']+=len(got)*len(degree(h))
    # Frobenius blocks on the two-leaf tree, with the weight applied only once.
    p=int(k.characteristic())
    for a,b in [(0,1),(1,2),(1,1)]:
        u=degree(1)[a]
        v=degree(1)[b]
        power=tuple(x+p*y for x,y in zip(u,v))
        for i,j in combinations(range(n),2):
            val=weights[i]*weights[j]*mono(tree([i,j]),power)
            a0=sum(c*mono(leaves[i],l)*mono(leaves[j],r) for (l,r),c in transition(u))
            a1=sum(c**p*mono(leaves[i],l)**p*mono(leaves[j],r)**p for (l,r),c in transition(v))
            assert val==weights[i]*weights[j]*a0*a1
            st['mixed']+=1
    # Use a symbolic addition parameter for both triangular submatrices.
    P=max(points,key=lambda T:int(T.order()))
    W=min(8,int(P.order()))
    for b in range(W):
        for L in (b+1,W-b):
            q=int(k.cardinality())
            def entry(i,j):
                U=tuple(R(x) for x in ((int(i))*P))
                V=tuple(R(x) for x in ((-int(j))*P))
                _,y,z=add(U,V)
                return y**q-y*z**(q-1)
            M=matrix(R,L,L,entry)
            assert all(bool(M[i,j])==(i==j) for i in range(L) for j in range(L))
            st['triangles']+=1


def main():
    set_random_seed(9175)
    st=Counter()
    for q,eq in [(2,[0,0,1,1,0]),(4,[1,1,0,0,1]),(5,[0,0,0,1,1]),
                 (7,[1,1,1,2,3]),(8,[0,0,1,0,1]),(9,[0,1,0,1,2]),
                 (11,[0,0,0,1,0]),(13,[1,2,3,4,5])]:
        k=GF(q,name='a')
        if q==4:eq[1]=k.gen()
        if q==9:eq[4]=k.gen()
        E=EllipticCurve(k,eq)
        pts=sorted(E.points(),key=lambda P:tuple(int(x) if k.degree()==1 else k(x).to_integer() for x in P))
        B,A=build(E)
        check_outer(E,pts,B,st)
        st['models']+=1
        if len(pts)>=5 and q in (2,4,5,8,9,11):check_dp(E,pts,A,st)
    assert st['hits'] and st['trees'] and st['mixed']
    print('Models={models}, nonzero outer products={matrix}, with O={original}, equal={equal}, opposite={opp}.'.format(**st))
    print('Subset trees={trees}, origin sums={hits}, endpoint states={states}, moments={moments}, mixed monomials={mixed}, rank checks={triangles}.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
