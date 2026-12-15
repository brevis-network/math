"""Exact bounded examples of hankel-covers.md. No input arguments."""
from collections import Counter
from itertools import combinations, product
from sage.all import GF, matrix, prod, vector, set_random_seed


def direct(k, D, W, tables):
    all_v = {(c,i) for c,d in enumerate(D) for i in range(d)}
    edges = {v:[] for v in all_v}
    for S, table in tables.items():
        for J in product(*(range(D[c]) for c in S)):
            E = set(zip(S,J))
            t = sum(W[c]*j for c,j in E)
            for x in E:
                if table[t]: edges[x].append((E, table[t]))
    def rec(left):
        if not left:
            return k.one()
        chosen = min(left)
        return sum((w*rec(left-E) for E,w in edges[chosen] if E <= left),k.zero())
    return rec(all_v)


def multiply(A, B, zero):
    C = {}
    for x,c in A.items():
        for y,d in B.items():
            if x & y: continue
            C[x|y] = C.get(x|y,zero) + c*d
    return {a:b for a,b in C.items() if b}


def interpolated(k, D, W, tables, st, check_direct=False):
    length = max(map(len,tables.values()))
    pts = list(k)[:length]
    assert len(pts) == length
    inv = matrix(k, [[x**i for x in pts] for i in range(length)]).inverse()
    labels = {S:inv*vector(k,f) for S,f in tables.items()}
    unit, z = k.one(), k.zero()
    vals = {0:unit}
    slots = []
    for r,x in enumerate(pts):
        active = {0:unit}
        for S, weights in labels.items():
            mask = sum(2**c for c in S)
            active = multiply(active,{0:unit, mask:weights[r]},z)
        slots.append(list(active.items()))
        factors = {}
        for C, w in active.items():
            v = {0:w}
            for c in range(len(D)):
                if C & (2**c):
                    base = sum(D[:c])
                    L = {2**(base+j):x**(j*W[c]) for j in range(D[c])}
                    v = multiply(v,L,z)
            for mon, coeff in v.items():
                factors[mon] = factors.get(mon,z)+coeff
        vals = multiply(vals, factors,z)
        st['slots'] += 1
    ans = vals.get(2**sum(D)-1,z)
    if check_direct:
        def accumulate(i, used, weight):
            if i == len(pts):
                st['products'] += 1
                return weight if all(len(A)==d for A,d in zip(used,D)) else z
            if any(len(A)+len(pts)-i < d for A,d in zip(used,D)):
                return z
            tot = z
            for C, w in slots[i]:
                new = list(used)
                for c in range(len(D)):
                    if C & (1<<c):
                        if len(new[c]) >= D[c]: break
                        w *= prod([(pts[i]-y)**W[c] for y in new[c]],unit)
                        new[c] = new[c]+(pts[i],)
                else:
                    tot += accumulate(i+1,new,weight*w)
            return tot
        test = accumulate(0,[() for d in D],unit)
        assert test == ans
        st['direct'] += 1
    return ans


def digit_sum(z,B):
    s = 0
    while z:
        z,a = divmod(z,B)
        s += a
    return s


def carries(st):
    for B in (2,3,5,7):
        for vals in product(range(10),repeat=4):
            total = 0
            seq = list(vals)
            carry = 0
            while any(seq) or carry:
                carry = (sum(a%B for a in seq)+carry)//B
                total += carry
                seq = [a//B for a in seq]
            assert sum(digit_sum(a,B) for a in vals)-digit_sum(sum(vals),B)==(B-1)*total
            st['carry'] += 1
    for L in range(2,40,2):
        for h in range(1,L):
            if L % (2*h): continue
            # An alternating path has a forced unique matching when its length is even.
            left, right = set(range(L)), set(range(L))
            out = {}
            while left:
                i = min(left)
                avail = {i+h,i-h}&right
                assert len(avail)==1
                j, = avail
                assert left == right
                assert {i+h,i-h}&left == {j}
                out[i], out[j] = j, i
                left.difference_update((i,j))
                right.difference_update((i,j))
            assert all(out[i]==(i+h if (i//h)%2==0 else i-h) for i in range(L))
            st['shift'] += 1


def main():
    set_random_seed(62054)
    k = GF(16,name='a')
    values = list(k)
    st = Counter()
    for d,w,types in [
        ((2,2),(1,1),[(0,1)]),
        ((2,2,2),(1,2,1),[(0,1,2),(0,1),(1,2),(0,2)]),
        ((3,3,3),(1,2,4),[(0,1,2)]),
        ((1,2,2,1),(1,1,2,1),[(0,1),(1,2),(2,3),(0,1,2),(1,2,3),(0,3)]),
        ((2,2,1,1),(1,1,1,1),[(0,1),(2,3),(0,2),(1,3),(0,1,2,3)])]:
        width = 1+max(sum(w[c]*(d[c]-1) for c in S) for S in types)
        for n in range(7):
            tables = {S:[values[(t*t+3*t+5*n+r*t+2*r*n+1)%16] for t in range(width)]
                      for r,S in enumerate(types)}
            ref = direct(k,d,w,tables)
            test = interpolated(k,d,w,tables,st,check_direct=width<=6)
            assert test == ref
            st['nonzero'] += bool(ref)
            st['tests'] += 1
    carries(st)
    assert 0 < st['nonzero'] < st['tests']
    print('Covers={tests}, nonzero sums={nonzero}, interpolated slots={slots}, direct Vandermonde checks={direct}, terminal products={products}.'.format(**st))
    print('Carry identities={carry}, forced half-block swaps={shift}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
