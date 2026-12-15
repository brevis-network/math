"""Toy complete quadratic characters.  All phase cancellations are exact."""
from itertools import product
from math import gcd
from collections import Counter
from mpmath import mp


def rootsum_zero(h,k):
    # Divide by the cyclotomic polynomial over the integers.
    polys = {2:(1,1),3:(1,1,1),4:(1,0,1),5:(1,1,1,1,1),
             6:(1,-1,1),8:(1,0,0,0,1),9:(1,0,0,1,0,0,1),
             10:(1,-1,1,-1,1),12:(1,0,-1,0,1)}
    row = [h[i] for i in range(k)]
    f = polys[k]
    for i in reversed(range(k-len(f)+1)):
        v = row[i+len(f)-1]
        for j,c in enumerate(f):row[i+j]-=v*c
    return not any(row)


def support(k,abc,xy,lm):
    a,b,c = abc
    x,y = xy
    j,h = lm
    A = list(product(range(k),repeat=2))
    K = [(r,s) for r,s in A
         if not ((2*a*r+b*s)%k or (b*r+2*c*s)%k or (x*r+y*s)%k)]
    def L(r,s):return (a*r*r+b*s*r+c*s*s+j*r+h*s)%k
    Z = [(v,w) for v,w in A if all((L(r,s)-v*r-w*s)%k==0 for r,s in K)]
    assert len(Z)*len(K)==len(A)
    for v,w in A:
        for z in range(-1,2):
            hist = Counter((L(r,s)+z*(x*r+y*s)-v*r-w*s)%k for r,s in A)
            if (v,w) not in Z:assert rootsum_zero(hist,k)
    if abc==(1,0,1) and xy==(0,0):assert len(Z)==(k//gcd(2,k))**2
    return len(Z),len(A)-len(Z)


def gaussian():
    mp.dps = 110
    errors = []
    for k,T in product((2,3,4,6,9,12),(1,2,3,5)):
        est = 4*mp.exp(-mp.pi*T*T)
        for u in range(k):
            z = mp.fsum(mp.exp(-mp.pi*((mp.mpf(u)/k+i)/T)**2)
                        for i in range(-60,61))/T
            err = abs(z-1)
            assert err<est
            errors.append(err/est)
    return len(errors),max(errors)


if __name__=='__main__':
    total = remaining = dropped = 0
    for k in (2,3,4,5,6,8,9,10,12):
        for abc,xy,lm in product(((1,0,1),(1,2,1),(0,0,0),(2,3,4)),
                                  ((0,0),(2,1)),((0,0),(1,3))):
            a,b = support(k,abc,xy,lm)
            total += 1
            remaining += a
            dropped += b
    print("forms",total,"retained",remaining,"discarded",dropped)
    n,ratio = gaussian()
    print("Gaussian residue checks",n,"largest fraction of bound",mp.nstr(ratio,8))
    print("PASS")
