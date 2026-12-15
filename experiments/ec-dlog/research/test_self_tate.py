"""Only enumerated toy groups for self-tate.md; no external input."""
from collections import Counter
from functools import lru_cache
from math import gcd
from sage.all import GF, EllipticCurve, factor, prod, set_random_seed


def direct_group(E):
    O = E(0)
    pts = list(E.points())
    order = {T:int(T.order()) for T in pts}
    g = max(pts,key=order.get)
    a = order[g]
    b = len(pts)//a
    for h in pts:
        if order[h] != b: continue
        loc = {i*g+j*h:(i,j) for i in range(a) for j in range(b)}
        if len(loc) == len(pts): break
    assert set(loc) == set(pts) and loc[O] == (0,0)
    return pts,order,g,h,loc


def tate_table(E):
    k = E.base_field()
    q = int(k.cardinality())
    @lru_cache(None)
    def tau(A,B,s):
        if not A or not B or s==1: return k.one()
        assert not s*A and (q-1)%s==0
        ans = A.tate_pairing(B,s,1,q=q)
        assert ans**s==1 and ans
        return ans
    return tau


def test_trace_two(E,st):
    k = E.base_field()
    pts,order,g,h,loc = direct_group(E)
    N = len(pts)
    assert N == k.cardinality()-1
    tau = tate_table(E)
    gg = tau(g,g,N)
    gh = tau(g,h,N)
    hh = tau(h,h,N)
    assert gh == tau(h,g,N)
    def B(P,Q):
        i,j = loc[P]
        a,b = loc[Q]
        return gg**(i*a)*gh**(j*a+i*b)*hh**(j*b)
    st['trace2'] += 1
    st['full'] += int(E.j_invariant().minpoly().degree() == k.degree() and k.degree()>1)
    st['noncyclic'] += bool(h)
    for P in pts:
        assert tau(P,P,N)==B(P,P)
        assert B(P,g) == tau(P,g,N)
        assert B(P,h) == tau(P,h,N)
        e = int(B(P,P).multiplicative_order())
        r = order[P]
        assert r%e==0 and (N//e)%((r//e)**2)==0
        assert sum(B(P,Q)==1 for Q in pts) == N//r
        st['pairings'] += 1
    for Y in (2,3,5):
        small = int(prod(l**e for l,e in factor(N) if l<=Y))
        primes = [int(l) for l,e in factor(N) if l>Y]
        bad = 0
        for P in set(small*T for T in pts):
            e = int(B(P,P).multiplicative_order())
            if e != order[P]:
                bad += 1
                assert not any(e%l==0 and order[P]%l!=0 for l in primes)
                st['miss'] += 1
                continue
            assert not e*P
            images = {B(P,P)**i:i for i in range(e)}
            brute = {i*P:i for i in range(e)}
            for Q in set(small*T for T in pts):
                ans = images.get(B(Q,P))
                if ans is not None and ans*P != Q:
                    st['rejected'] += 1
                    ans = None
                assert ans == brute.get(Q)
                st['first_queries'] += 1
        assert bad*small <= sum(2*N//l for l in primes)
        st['bounds'] += 1


def test_mixed(E,st):
    k = E.base_field()
    q = int(k.cardinality())
    pts,order,g,h,loc = direct_group(E)
    N = len(pts)
    tau = tate_table(E)
    D = int(prod(l**e for l,e in factor(N) if l>2 and (q-1)%l==0))
    assert (q-1)%D and D>1
    llist = [int(l) for l,e in factor(D)]
    proj = list(set((N//D)*P for P in pts))
    st['mixed'] += 1
    for A in proj:
        # Prime-by-prime condition used only by the reference check.
        ok = True
        for l in llist:
            if order[A]%l: continue
            G = (order[A]//l)*A
            if tau(G,A,l)==1: ok = False
        steps = []
        G = A
        M = D
        u = 1
        while G:
            s = gcd(M,q-1)
            assert s>1
            M //= s
            b = tau(M*G,A,s)
            e = int(b.multiplicative_order())
            assert order[G]%e==0
            steps.append((G,M,s,u,{b**i:i for i in range(e)}))
            G = e*G
            u *= e
            assert G == u*A and order[A]%u==0
            if M*G:
                assert not ok
                st['fallback'] += 1
                break
        else:
            assert u==order[A]
            st['completed'] += 1
            st['repeated'] += len(steps)>=2
            st['empty_step'] += any(len(y[-1])==1 for y in steps)
            brute = {i*A:i for i in range(u)}
            # All target positions for small groups, subsample in a fixed order otherwise.
            for Q in sorted(proj,key=lambda T:loc[T])[:40]:
                H,z = Q,0
                for G,M,s,v,images in steps:
                    if s*M*H: break
                    x = images.get(tau(M*H,A,s))
                    if x is None: break
                    z += v*x
                    H -= x*G
                    if M*H: break
                else:
                    assert (z if not H else None) == brute.get(Q)
                    st['second_queries'] += 1
                    continue
                assert Q not in brute
                st['second_queries'] += 1


def main():
    set_random_seed(17997)
    st = Counter()
    for q in (7,11,13,17,25,27,31,37,43,49,121,125):
        k=GF(q,name='a')
        a=k.gen()
        coeff={7:[(0,5)],11:[(0,7)],13:[(1,2),(3,3)],17:[(0,5),(1,0)],
               25:[(2*a+2,0),(2*a+2,2*a+2)],27:[(0,2*a*a+a+2)],31:[(0,25)],
               37:[(0,15),(1,8),(1,11)],43:[(0,13)],49:[(0,2*a+6),(0,a+5)],
               121:[(0,7*a+4)],125:[(a*a,0),(a*a,a*a)]}[q]
        for x,y in coeff:
            E=EllipticCurve(k,[0,2 if q==27 else 1,0,x,y])
            test_trace_two(E,st)
    for q,a,b in [(19,1,2),(19,2,4),(31,0,2),(31,0,3),(37,0,2),
                  (43,0,3),(43,0,5),(61,0,5),(61,0,24),(73,0,10),
                  (73,4,28),(97,0,2),(97,0,34)]:
        E=EllipticCurve(GF(q),[1,0,0,a,b])
        test_mixed(E,st)
    assert min(st[x] for x in ('full','noncyclic','miss','rejected','fallback','repeated'))>0
    print('Trace-two models={trace2}, noncyclic={noncyclic}, full nonprime definition field={full}.'.format(**st))
    print('Self pairings={pairings}, density bounds={bounds}, failed base checks={miss}, target comparisons={first_queries}, rejections after final group check={rejected}.'.format(**st))
    print('Other traces={mixed}, completed bases={completed}, with repeated steps={repeated}, containing a trivial read={empty_step}, fallback bases={fallback}, target comparisons={second_queries}.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
