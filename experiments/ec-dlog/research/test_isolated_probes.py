"""Fixed examples for the one-window reduction. No lattice-sum solver is used."""
from collections import defaultdict
from itertools import product
from math import gcd, isqrt
from test_periodic_probes import lift,unit_lift


def ceilroot(n):
    return isqrt(n-1)+1


def sphere(B,s,k,C):
    J = s*(B-1)**2//4
    U = ceilroot(J)
    for x in product(range(-U,U+1),repeat=k):
        j = sum(h*h for h in x)
        if j<=J:
            yield j,C+sum(t*B**h for h,t in enumerate(x)),x


def selected(f,B,s):
    k = 1
    while 8*s*B**(k+1)<=f:
        k+=1
    q = B**k
    a = (f+q//2)//q
    assert 1<=k<s and 4*s<=a<=8*s*B+1
    U = ceilroot(s*(B-1)**2//4)
    offset = U*(q-1)//(B-1)
    assert 0<a*q-offset and a*q+offset<2*f
    return k,a*q


def sparse():
    # Every value is computed from gcd. The constructed support is used to
    # verify the existence of a good center and is not needed in the search.
    B,s = 5,11
    S = (2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297)
    count = collided = recovered = 0
    for f,g in product(S,repeat=2):
        if f>=g:continue
        M = f*g
        assert 2**s<f and M<B**s
        k,C = selected(f,B,s)
        def weight(i):
            return {f:1,g:-1,M:0,1:0}[gcd(i,M)]
        layers = defaultdict(list)
        for j,i,x in sphere(B,s,k,C):
            if weight(i):
                assert i in (f,g) and 0<i<2*f
                layers[j].append((i,x,weight(i)))
        J = min(layers)
        row = layers[J]
        collided += int(sum(h for i,x,h in row)==0)
        assert len(row)<=4*2**k
        for i,x,h in row:
            assert len([v for t,v,y in row if t==i and
                        all((a-b)%2==0 for a,b in zip(v,x))])==1
        L = 1009
        assert L>2*ceilroot(s*(B-1)**2//4)+2*s*len(row)**2+2
        for t in range(L):
            sums = defaultdict(int)
            for i,x,h in row:
                label = sum(t**j*a for j,a in enumerate(x))%L
                sums[label]+=h
            if any(sums.values()):
                lab = next(a for a,z in sums.items() if z)
                hits = [(i,x,h) for i,x,h in row
                        if sum(t**j*a for j,a in enumerate(x))%L==lab]
                assert sum(h for i,x,h in hits)!=0
                for r in range(k):
                    for choice in sorted(set(x[r] for _,x,_ in hits)):
                        child = [(i,x,h) for i,x,h in hits if x[r]==choice]
                        if sum(h for i,x,h in child):
                            hits=child
                            break
                    else:
                        raise AssertionError
                assert len(hits)==1 and M%hits[0][0]==0
                recovered += 1
                break
        count += 1
    assert recovered==count
    print("sparse shells",count,"zero total before labels",collided,
          "recovered",recovered)
    return collided


def cancellation():
    # Same center, minimal shell and coefficients of opposite signs.
    B,s,f,g = 5,11,2203,2207
    k,C = selected(f,B,s)
    hits = [(j,x,1 if i==f else -1) for j,i,x in sphere(B,s,k,C)
            if i in (f,g)]
    h = min(j for j,x,a in hits)
    hits = [(x,a) for j,x,a in hits if j==h]
    assert sum(a for x,a in hits)==0
    assert any(sum(a for x,a in hits if sum(t**j*y for j,y in enumerate(x))%101==b)
               for t in range(101) for b in range(101))
    print("opposite weights, center",C,"shell",h,"vectors",hits)
    return True


def interval():
    cases = 0
    for M in range(3,500,2):
        div = [i for i in range(2,M) if M%i==0]
        for j,f in enumerate(div):
            active = set(div[j::2])
            assert f==min(active)
            for i in range(1,2*f):
                if gcd(i,M) in active:
                    assert i in active and i<M
                    cases+=1
    print("anomalies inside a sparse interval",cases)


def elliptic():
    # Small center constants are used here so the fixed prime order fits.
    p,A,B,x,y,r = 59,2,25,0,5,61
    W = lift(A,B,x,y,p,r,1)
    u = W(r+2)*pow(W(2)*W(r+1),-1,p)%p
    gamma = W(r+1)*pow(u,-((r+1)//2),p)%p
    c = unit_lift(pow(gamma,-pow(r,-1,p-1),p),r,pow(gamma,-1,p),p,1)
    a = [pow(c,i*i,p)*W(i)%p for i in range(r)]
    F = [sum(a[(i*j+1)%r] for j in range(r))%p for i in range(r)]
    assert F==[r*c%p]+[0]*(r-1)
    for z in range(r):
        k = 2
        q = 3**k
        C = ((z+q//2)//q)*q
        row = defaultdict(int)
        for h,i,X in sphere(3,3,k,C):
            row[h] += F[(i-z)%r]
        assert any(v%p for v in row.values())
        assert row[min(h for h,v in row.items() if v%p)]%p==r*c%p
    print("complete inner period, outer signed shells",r)


if __name__=='__main__':
    interval()
    c0 = sparse()
    c1 = cancellation()
    assert c0 and c1
    elliptic()
    print("PASS")
