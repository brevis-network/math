"""Exact checks for three-quarter.md and invariant-sampling.md on toy inputs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, factorial
from sage.all import EllipticCurve, GF


def exponents():
    checked = 0
    half = Q(1,2)
    for den in (1000, 1001, 1113, 1500, 2500, 4096, 10000, 25000):
        t = Q(1,den)
        j = ceil(1/(2*t))
        d = Q(1,(1 << (j+2))-2)
        k = half-(j+1)*d
        l = half+d
        if j < 600:
            e,f = half,half
            for _ in range(j):
                e,f = e/(2*e+2),(e+f+1)/(2*e+2)
            assert (f-half,e+half)==(k,l)
        assert 0 <= k <= half and half <= l <= Q(2,3)
        s = min(t,d)/1000
        eta=s/100
        D=2+4*l
        for i,jj,ww in product((1,Q(3,2),2), (1,Q(3,2),2), (0,Q(1,2),1)):
            a, b, w = half-i*s, Q(1,4)-jj*t, ww*eta
            for h in (0, (a+b-half+w+eta)/2, a+b-half+w+eta):
                assert 0 <= h <= b and a+2*b <= (1-w)*(1-eta)
                raw=(h+2*a+b,3*a+4*b-(1-w),
                     (1+2*k)*(1-w)+4*l*h+(4*l-1-2*k)*a+(2-4*k+4*l)*b,
                     (2*k-2*l)*(1-w)+(2*l-1)*h+(6*l-2*k)*a+(10*l+1-4*k)*b)
                R=(h-b,a+2*b-1+w,
                   (1+2*k)*(1-w)+4*l*h-(3+2*k)*a-4*k*b,
                   (2*k-2*l)*(1-w)+(2*l-1)*h+(2*l-2*k-2)*a+(6*l-1-4*k)*b)
                for z,r,dd in zip(raw,R,(2,2,D,D)):
                    assert z-dd*(a+b)==r
                    assert r+dd*eta <= -dd*s/4
                assert R[2] <= -d+8*s and R[3] <= l-Q(3,2)+2*eta+4*s
                assert 1-a-b+t<=Q(1,4)+5*t
                checked+=1
    # Prove the two strict numerical margins with an Archimedean lower sum.
    assert 16*Q(759,5000)**2*sum(Q(1,factorial(i)) for i in range(10))>1
    assert 12*Q(759,5000) < Q(135,100)**2
    assert 12*(Q(1,4)+Q(5,2500)) < Q(174,100)**2
    for n in range(1600,10000):
        assert Q(49,50)*(33*n//50)>2*ceil(Q(8*n,25))
    print(f'Harman bounds: {checked} parameter sets with four exact margins, 8400 rounding checks')


def normal_forms():
    # Check every raw tuple with xy nonzero, including the singular ones.
    paired=0
    table={}
    for p in (5,7,11,13,17,19):
        F=GF(p)
        counts=Counter()
        traces={}
        for a,z in product(F,F):
            if not z: continue
            b=z**2-z**3-a*z
            if 4*a**3+27*b**2==0:
                traces[(a,z)]=None
            else:
                E=EllipticCurve(F,[a,b])
                traces[(a,z)]=(int(E.cardinality()),int(E(z,z).order()))
        for a,x,y in product(F,repeat=3):
            if not x or not y: continue
            c=x/y
            b=y*y-x**3-a*x
            aa=c**4*a
            z=c**2*x
            assert z==c**3*y and z*z-z**3-aa*z==c**6*b
            counts[(aa,z)]+=1
            if traces[(aa,z)] is None:
                assert 4*a**3+27*b**2==0
                continue
            E=EllipticCurve(F,[a,b])
            assert traces[(aa,z)]==(int(E.cardinality()),int(E(x,y).order()))
        assert set(counts.values())=={p-1} and len(counts)==p*(p-1)
        even=[v for v in traces.values() if v and v[1]%2==0 and (v[0]-p-1)**2<p]
        odd=[v for v in traces.values() if v and v[0]%2==1]
        assert even and odd
        table[p]=even,odd
        print(f'F_{p} raw={sum(counts.values())} normal={len(counts)} fibre={p-1} even={len(even)} odd={len(odd)}')
    for p,u in combinations(table,2):
        for (_,r),(_,s) in product(table[p][0],table[u][1]):
            mult=(3*5*7*9*11*13*15*17*19*21*23*25*27)**5
            first=[(mult*2**j)%r==0 for j in range(8)]
            second=[(mult*2**j)%s==0 for j in range(8)]
            assert not first[0] and first[-1] and len(set(second))==1
            assert first!=second
            paired+=1
    print(f'Canonical pairs meeting the two order conditions: {paired}')


def sign(x):
    return 1-2*(x.bit_count()%2)


def biases():
    count=checks=misses=0
    for t,m in ((2,3),(3,4),(3,5),(4,6),(4,9)):
        F=GF(2**t,name='a')
        mask=[]
        for u,v in product(F,F):
            z=0
            for i in range(m):
                z |= int(v.polynomial()[0]) << i
                v*=u
            mask.append(z)
        size=2**m
        bias=[sum(sign(w&y) for y in mask) for w in range(size)]
        for w in range(1,size):
            roots=sum(not sum(u**i for i in range(m) if (w>>i)&1) for u in F)
            assert bias[w]==roots*2**t and roots<=m-1
            count+=1
        # Test all singleton targets plus selected larger sets and complements.
        choices=[[i] for i in range(size)]
        choices += [list(range(0,size,i)) for i in range(1,9)]
        choices += [[j for j in range(size) if (j*j+j+i)%11<4] for i in range(11)]
        for G in choices:
            if not G: continue
            g=set(G)
            z=Counter(x^y for x,y in product(g,mask))
            dead=size-len(z)
            misses+=dead
            assert sum(z.values())==len(mask)*len(g)
            lhs=sum((size*z[i]-len(mask)*len(g))**2 for i in range(size))
            # Exact Parseval identity for the centred convolution.
            rhs=size*sum((bias[w]*sum(sign(w&i) for i in g))**2 for w in range(1,size))
            assert lhs==rhs
            assert dead*len(g)*2**(2*t) <= size**2*(m-1)**2
            checks+=1
    print(f'Binary masks: {count} nonzero frequencies, {checks} Parseval identities, {misses} missed starts')


if __name__=='__main__':
    exponents()
    biases()
    normal_forms()
