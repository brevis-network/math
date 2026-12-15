"""Fixed tests for the signed index and monomer identities."""
from collections import Counter
from itertools import product, combinations
from sage.all import GF, matrix, vector, prod, set_random_seed
from test_hankel_covers import multiply


def orbits(k):
    out = []
    used = {k.zero(), k.one()}
    for x in k:
        if x in used: continue
        y = 1/x
        assert x != y
        assert 1/(x+1)+1/(y+1)==1
        out.append((x,y))
        used.update((x,y))
    assert len(used) == k.cardinality()
    return out


def solve_pair_weights(k, d, w, b, pairs):
    if d==1: return []
    H = matrix(k,[[x**(i*w)+y**(i*w) for x,y in pairs[:d-1]] for i in range(1,d)])
    return list(H.solve_right(vector(k,[b*b]*(d-1))))


def singleton_tests(k, st):
    pairs = orbits(k)
    vals = list(k)
    for d in range(1,10):
        for w in (1,2,8):
            for b in (k.zero(),k.one(),k.gen()):
                rho = solve_pair_weights(k,d,w,b,pairs)
                def linear(x): return {1<<j:x**(w*j) for j in range(d)}
                def unit_add(A,a):
                    return {0:k.one(),**{i:a*v for i,v in A.items()}}
                f = unit_add(linear(k.one()),b)
                for (x,y),r in zip(pairs,rho):
                    p = multiply(linear(x),linear(y),k.zero())
                    f = multiply(f,unit_add(p,r),k.zero())
                for mask in range(2**d):
                    assert f.get(mask,k.zero()) == b**mask.bit_count()
                    st['monomials'] += 1
                st['singles'] += 1
    for i,(x,y) in enumerate(pairs):
        A = 1/(x+1)
        for u,v in pairs[:i]:
            B = 1/(u+1)
            # In the binary prime field the trace has two values.
            points = [t for t in vals if t.trace()==0]
            assert all((t*A).trace()==(t*(A+1)).trace() for t in points)
            assert 2*sum((t*A).trace()==(t*B).trace() for t in points)==len(points)
            st['balanced'] += 1


def direct(k,D,W,basis,edges):
    V = {(c,i) for c,d in enumerate(D) for i in range(d)}
    options = {v:[] for v in V}
    for S,eps,mu in edges:
        for J in product(*(range(D[c]) for c in S)):
            T = set(zip(S,J))
            weight = mu[sum(f*W[c]*j for c,f,j in zip(S,eps,J))]
            for v in T:
                options[v].append((T,weight))
    def rec(left):
        if not left: return k.one()
        v = min(left)
        ans = basis[v[0]]*rec(left-{v})
        for T,weight in options[v]:
            if T<=left:
                ans += weight*rec(left-T)
        return ans
    return rec(V)


def interpolated(k,D,W,basis,edges,st):
    unit,zero = k.one(), k.zero()
    pairs = orbits(k)
    pts = [z for p in pairs for z in p]
    max_width = max(max(abs(i) for i in mu) for S,eps,mu in edges)
    pts = pts[:2*max_width+1]
    tset = list(range(-max_width,max_width+1))
    inv = matrix(k, [[x**t for x in pts] for t in tset]).inverse()
    # Keep the two endpoints as independent masks inside one aggregate slot.
    slots = [{0:unit} for _ in pairs]
    for S,eps,mu in edges:
        sol = inv*vector(k,[mu.get(t,zero) for t in tset])
        for j,q in enumerate(sol):
            mask = sum(1<<(2*c+((f<0)^(j%2))) for c,f in zip(S,eps))
            slots[j//2] = multiply(slots[j//2],{0:unit, mask:q},zero)
    for c,d in enumerate(D):
        rho = solve_pair_weights(k,d,W[c],basis[c],pairs)
        for j,q in enumerate(rho):
            slots[j] = multiply(slots[j],{0:unit, 3<<(2*c):q},zero)
    factors = []
    for (x,y),slot in zip(pairs,slots):
        if len(slot)>1:
            factors.append(((1/(x+1),1/(y+1)),list(slot.items())))
    def rec(h,seen,need,prod_w):
        if any(len(X)>d or len(X)+2*(len(factors)-h)<d for X,d in zip(seen,need)):
            return zero
        if h == len(factors):
            st['leaves'] += 1
            return prod_w
        (l,r),slot = factors[h]
        out = zero
        for mask,weight in slot:
            used = [list(X) for X in seen]
            for c,d in enumerate(D):
                for bit,x in enumerate((l,r)):
                    if mask & (1<<(2*c+bit)):
                        weight *= x**(-W[c]*(d-1))
                        weight *= prod([(x-y)**W[c] for y in used[c]],unit)
                        used[c].append(x)
            out += rec(h+1,used,need,prod_w*weight)
        return out
    ans = zero
    for delta in product((0,1),repeat=len(D)):
        w = prod([b**e for b,e in zip(basis,delta)],unit)
        if w:
            ans += rec(0,[[] for _ in D],[d-e for d,e in zip(D,delta)],w)
    return ans


def main():
    set_random_seed(13715)
    k = GF(32,name='a')
    st = Counter()
    singleton_tests(k,st)
    vals = list(k)
    for D,W in [((2,2),(1,2)),((1,2,1),(1,1,2)),((2,1,2),(2,1,1))]:
        for t in range(5):
            edges = []
            b = [vals[(c+t)%3] for c in range(len(D))]
            for r in range(2,len(D)+1):
                for S in combinations(range(len(D)),r):
                    for mode in (0,1):
                        eps = tuple((-1)**(mode*(c+1)+t) for c in S)
                        R = sum(W[c]*(D[c]-1) for c in S)
                        mu = {i:vals[(i*i+mode*i+2*i+3*t+r+sum(S)+1)%len(vals)]
                              for i in range(-R,R+1)}
                        edges.append((S,eps,mu))
            a = direct(k,D,W,b,edges)
            z = interpolated(k,D,W,b,edges,st)
            assert z==a
            st['instances'] += 1
            st['nonzero'] += bool(a)
    print('Singleton identities={singles}, coefficient comparisons={monomials}, paired trace checks={balanced}.'.format(**st))
    print('Signed matchings={instances}, nonzero results={nonzero}, joint Vandermonde leaves={leaves}.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
