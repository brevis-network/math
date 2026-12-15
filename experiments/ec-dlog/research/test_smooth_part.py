"""Fixed checks of the Hasse-interval counts and the class-number convention."""
from sage.all import GF, set_random_seed
from math import isqrt, comb, prod
from collections import Counter
from fractions import Fraction
from itertools import combinations


def primes(y):
    return [p for p in range(2,y+1) if all(p%r for r in range(2,isqrt(p)+1))]


def part(n,y):
    t=n
    for a in range(2,y+1):
        while t%a==0:t//=a
    return n//t


def interval(p,m,y,lo,k,J=1):
    # Fixed finite parameters, independent of the asymptotic prescriptions.
    q=p**m
    V=isqrt(q)//2
    I=range(q+2,q+2+V)
    B=lo**k
    eligible=[a for a in primes(y**J) if part(a-1,y)==a-1]
    P=[a for a in eligible if a>=lo and a!=p]
    A=[prod(c) for c in combinations(P,k)]
    assert len(set(A))==len(A) and 16*max(A)<=V and B*y**J<=V
    pairs=Counter()
    for a in A:
        hits=[n for n in range((I.start+a-1)//a*a,I.stop,a) if (n-1)%p]
        assert len(hits)*4*a>=V
        pairs.update(hits)
    def selected(n):
        a=n
        for l in eligible:
            while n%l==0:n//=l
        return a//n

    ok=set()
    marking=0
    for n in I:
        if (n-1)%p==0:continue
        f=selected(n)
        u=n
        small=1
        for l in eligible:
            while u%l==0:
                u//=l
                small*=l
                if small>=B:break
            if small>=B:break
        assert (small>=B)==(f>=B)
        if small>=B:
            ok.add(n)
            assert B<=small<B*y**J and f%small==0
            marking+=1
        cnt=sum(int(n%l==0) for l in P)
        assert pairs[n]==comb(cnt,k)
    assert set(pairs)<=ok and len(ok)==marking
    assert sum(pairs.values())*4>=sum((Fraction(V,a) for a in A),Fraction(0))
    # Compare to a direct sum over all permissible first-crossing divisors.
    upper=sum(1+V//d for d in range(B,B*y**J+1) if selected(d)==d)
    assert len(ok)<=upper
    print('J=%d q=%d^%d length=%d pairs=%d distinct=%d max_hits=%d passed=%d upper=%d'%
          (J,p,m,V,sum(pairs.values()),len(pairs),max(pairs.values()),len(ok),upper))


def form_count(D):
    # Schoof, Proposition 2.5. Nonprimitive reduced forms are included.
    assert D<0 and D%4 in (0,1)
    c=0
    weight=Fraction(0)
    for a in range(1,isqrt(-D//3)+1):
        for b in range(-a,a+1):
            y=b*b-D
            if y%(4*a):continue
            h=y//(4*a)
            if a>h or (b<0 and (abs(b)==a or a==h)):continue
            c+=1
            aut=6 if a==b==h else 4 if a==h and b==0 else 2
            weight+=Fraction(1,aut)
    assert 2*weight<=c<=6*weight
    return c


def classes(q):
    K=GF(q,name='v')
    p=int(K.characteristic())
    assert p>3
    sol=Counter(x**2 for x in K)
    done=set()
    hist=Counter()
    for a in K:
        for b in K:
            if (a,b) in done or 4*a**3+27*b*b==0:continue
            for u in K:
                if u:done.add((a*u**4,b*u**6))
            t=q-sum(sol[x**3+a*x+b] for x in K)
            if t%p:hist[t]+=1
    for t in range(-isqrt(4*q),isqrt(4*q)+1):
        if t%p:
            assert hist[t]==form_count(t*t-4*q)
    print('q=%d ordinary_traces=%d classes=%d'%(q,len(hist),sum(hist.values())))


def fundamental(D):
    for f in range(isqrt(-D),0,-1):
        if D%(f*f)==0 and D//(f*f)%4 in (0,1):
            return D//(f*f)
    raise AssertionError(D)


def repeats():
    total=0
    for p in primes(47):
        for j in range(1,12):
            q=p**j
            if q>2**20:break
            hist=Counter()
            for t in range(1,isqrt(4*q)+1):
                if t%p==0: continue
                D=fundamental(t*t-4*q)
                if D<-4:
                    hist[D]+=1
                    total+=1
            assert max(hist.values(),default=0)<=1
    print('Positive ordinary traces with fundamental discriminant below -4:',total)


if __name__=='__main__':
    set_random_seed(714)
    for p,m in ((2,34),(3,22),(65537,2),(11,10)):
        interval(p,m,47,11,2)
        interval(p,m,7,11,2,2)
        interval(p,m,3,5,2,3)
    for q in (5,7,11,13,17,19,23,25,29,31,37,41,43,49):
        classes(q)
    repeats()
    print('PASS')
