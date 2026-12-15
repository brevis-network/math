"""Small exact checks of the shell, index and Fourier steps in cubic-convolution."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd
from test_periodic_probes import lift, unit_lift
from test_divisor_probes import sizes, jet, check


def tables(N):
    # For B=5 the rational shell certificate has h0=1,h2=-15,h66=1/3.
    weights = {0:1,2:-15,66:pow(3,-1,N)}
    entries = defaultdict(list)
    for r,f,u,v in product(range(-8,9),repeat=4):
        t = r*r+f*f+u*u+v*v
        if t not in weights:
            continue
        x,y = r+2*f,u+2*v
        entries[x%5,y%5].append((x,y,weights[t]))
    assert len(entries)==25
    for E in entries.values():
        assert sum(w for x,y,w in E)%N==1
    return entries


def shared_layers():
    p,M,D = 113,5,3
    R = sizes(M,p,D)[2]
    N = p**R
    table = tables(N)
    W = lift(3,6,39,2,p,M,R)
    assert W(M)==0
    a = W(M+2)*pow(W(2)*W(M+1),-1,N)%N
    gamma = W(M+1)*pow(a,-((M+1)//2),N)%N
    c = unit_lift(pow(gamma,-pow(M,-1,p-1),p),M,pow(gamma,-1,N),p,R)
    def term(k):return pow(c,k*k,N)*W(k)%N
    sums = [0]*M
    pairs = [0]*M
    for i,j in product(range(M),repeat=2):
        for x,y,w in table[i,j]:
            u,v = (i-x)//5,(j-y)//5
            C = (x*y,u*y+x*v,u*v)
            z = sum(t*5**h for h,t in enumerate(C))
            assert z==i*j and u*u+v*v<=50
            sums[i] = (sums[i]+w*term(z+1))%N
            pairs[i] = (pairs[i]+w*term(z+1)*term(z-1))%N
    assert sums==[M*c%N]+[0]*(M-1)
    assert pairs[1:]==[pairs[1]]*(M-1)
    assert jet(sums,D,N)==[M*c%N]+[0]*(4*D)
    check(sums,p,D)
    check(pairs,p,D)
    return sum(map(len,table.values())),R


def fourier():
    # At a primitive fourth root, integer histograms reduce to two coordinates.
    group = list(product(range(4),repeat=3))
    cases = 0
    for x,y in product([(-3,1),(2,-1),(0,0),(1,-2),(2,2)],repeat=2):
        C = (x[0]*y[0],x[1]*y[0]+x[0]*y[1],x[1]*y[1])
        def q(u):
            return (u[0]**2+u[1]*u[2]-u[0]*u[1]+u[1]*y[0]+3*x[1]+2)%4
        for f in range(4):
            h = Counter()
            for u in group:
                t = f*q(u)
                for l in group:
                    h[(t+sum(l[j]*(C[j]-u[j]) for j in range(3)))%4]+=1
            r = f*q(C)%4
            for j in range(2):
                assert h[j]-h[j+2]==len(group)*((j==r)-(j+2==r))
            cases += 1
    return cases


def two_layers():
    cases = 0
    for p in (7,11,13):
        N = p**9
        T = tables(N)
        for i,j in product(range(-12,13),repeat=2):
            total = 0
            for a,b,w in T[i%5,j%5]:
                i0,j0 = (i-a)//5,(j-b)//5
                for c,d,t in T[i0%5,j0%5]:
                    x = (a,c,(i0-c)//5)
                    y = (b,d,(j0-d)//5)
                    C = [0]*5
                    for r,k in product(range(3),repeat=2):
                        C[r+k]+=x[r]*y[k]
                    assert sum(z*5**h for h,z in enumerate(C))==i*j
                    total += w*t
            assert total%N==1
            cases += 1
    return cases


if __name__=='__main__':
    terms,prec = shared_layers()
    print("simultaneous shell over 113^%d, summands"%prec,terms)
    print("two-layer cases in three prime power rings",two_layers())
    print("complete Fourier sums with signed digits",fourier())
    print("PASS")
