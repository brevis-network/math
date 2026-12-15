"""Exhaustive binary sampler and complete toy character comparisons for the two-table count."""
from cmath import exp, pi
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd


def binary_sweep(w, rows):
    length=2*rows+w-1
    entries=1<<rows
    universe=1<<length
    def sample(a,h):
        return sum(((a >> (i+w-1-h))&1)<<i for i in range(rows))
    def row(seed):
        a,b=divmod(seed,entries)
        cols=[sample(a,h) for h in range(w)]
        ys=[b]
        for x in cols:ys.extend([x^y for y in ys])
        return ys
    data=[row(i) for i in range(universe)]
    tests=0
    for a,b in combinations(range(1<<w),2):
        c=Counter((z[a],z[b]) for z in data)
        assert len(c)==entries**2 and set(c.values())=={universe//entries**2}
        tests+=1
    densities=[]
    for maxval in range(1,entries+1):
        counts=[sum(x<maxval for x in z) for z in data]
        mu=Q(sum(counts),universe)
        rho=Q(maxval,entries)
        assert mu==rho*(1<<w)
        assert sum((c-mu)**2 for c in counts)==universe*mu*(1-rho)
        misses=Q(counts.count(0),universe)
        assert mu*misses<=1
        densities.append(str(misses))
    print(f'Toeplitz {rows}x{w}: seeds={universe} pair laws={tests}, miss frequencies={",".join(densities)}')


def group_test(m,k,D):
    G=list(product(range(m),range(k)))
    # Nonuniform, sometimes nonsymmetric distribution on triples of columns.
    table=[[(i%m,(i*i+1)%k),((3*i+1)%m,(i+2)%k),((i*i+5)%m,(i*i*i+4)%k)]
           for i in range(2*m+k+1)]
    n=len(table)
    forms=list(product(range(-2,3),repeat=3))
    evaluations=negative=0
    roots=[exp(2j*pi*i/(m*k)) for i in range(m*k)]
    def ch(a,b,P):
        return roots[(k*a*P[0]+m*b*P[1])%(m*k)]
    for z in forms:
        if not any(z):continue
        j=next(i for i,v in enumerate(z) if v)
        v=abs(D*z[j])
        vals=[tuple(sum(z[i]*P[i][a] for i in range(3))%mod
                    for a,mod in enumerate((m,k))) for P in table]
        exact=Q(sum((x[0]+y[0])%m==0 and (x[1]+y[1])%k==0 for x in vals for y in vals),n*n)
        bad=0
        maxbias=0
        dft=0
        for a,b in G:
            val=sum(ch(a,b,x) for x in vals)/n
            dft+=val**2
            negative+=(val**2).real< -1.e-9
            if a*v%m==b*v%k==0:
                bad+=1
            else:maxbias=max(maxbias,abs(val))
        assert bad==gcd(m,v)*gcd(k,v)<=v*v
        assert abs(dft/(m*k)-float(exact))<1.e-10
        assert float(exact)<=bad/(m*k)+maxbias**2+1.e-10
        evaluations+=1
    print(f'Group {m} x {k}, D={D}: compared {evaluations} two-sample probabilities, negative real parts={negative}')


if __name__=='__main__':
    for r,w in [(2,3),(3,3),(4,3),(1,6)]:
        binary_sweep(w,r)
    for m,k,D in [(11,1,6),(12,3,2),(15,5,6),(10,10,3)]:
        group_test(m,k,D)
