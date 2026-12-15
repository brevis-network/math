"""Check the integer-ball majorant, character budget, and greedy test on small groups."""
import cmath
from collections import Counter
from itertools import product
from math import gcd, isqrt, pi


def ball(d,r):
    if d==0:
        yield ()
        return
    for a in range(-isqrt(r),isqrt(r)+1):
        for v in ball(d-1,r-a*a):
            yield (a,)+v


def test(mods,D,cols,R):
    G=list(product(*(range(m) for m in mods)))
    size=len(G)
    idx={z:i for i,z in enumerate(G)}
    def add(x,y):
        return tuple((a+b)%m for a,b,m in zip(x,y,mods))
    def mul(a,x):
        return tuple(a*b%m for b,m in zip(x,mods))
    def char(c,t):
        return cmath.exp(2j*pi*sum(a*b/m for a,b,m in zip(c,t,mods)))
    zero=G[0]
    B=[mul(D,g) for i,g in enumerate(G) if i%7!=3]
    tab={g:sum(char(g,t) for t in B)/len(B) for g in G}
    eps=max(abs(tab[g]) for g in G if mul(D,g)!=zero)
    # Analogue of the amplification step with just two summands.
    sums=Counter(add(t,w) for t in B for w in B)
    chosen=[]
    for j in range(cols):
        def A(z):
            val=zero
            for a,b in zip(z,chosen):
                val=add(val,mul(a,b))
            return val
        small=list(ball(j,R**2))
        large=list(ball(j,4*R**2))
        im=Counter(A(z) for z in large)
        assert max(im.values())<=5**j and len(large)<=5**j*len(small)
        major=Counter()
        for x,bx in im.items():
            for y,by in im.items():major[add(x,mul(-1,y))]+=bx*by
        support=set(A(z) for z in small)
        assert all(major[g]>=len(small) for g in support)
        hs=[abs(sum(v*char(c,z) for z,v in im.items()))**2/(size*len(small)) for c in G]
        assert abs(sum(hs)-major[zero]/len(small))<1.e-8
        assert sum(hs)<=25**j+1.e-8 and max(hs)<=25**j*len(small)/size+1.e-8
        for a in range(1,R+1):
            bad=sum(num for u,num in sums.items() if mul(a,u) in support)/len(B)**2
            freq=sum(hs[idx[c]]*tab[mul(-a,c)]**2 for c in G)
            plain=sum(num*major[mul(a,u)] for u,num in sums.items())/(len(B)**2*len(small))
            assert abs(plain-freq)<1.e-8 and bad<=plain+1.e-10
            special=sum(mul(a*D,c)==zero for c in G)
            assert special<=a*a*D*D
            assert plain<=special*max(hs)+eps**2*sum(hs)+1.e-9
        rel=[v for v in ball(j+1,R**2) if v[-1]>0]
        col=next(x for x in sums if all(add(A(v),mul(v[-1],x))!=zero for v in rel))
        chosen.append(col)
        assert all(not any(z) or A(z)!=zero for z in ball(j+1,R**2))
    print('G=%s D=%d ball=%d choices=%s' % (mods,D,R,chosen))


if __name__=='__main__':
    for row in (((127,),1,4,2),((409,),1,4,3),((18,22),2,3,2),((19,17),1,4,2)):
        test(*row)
    print('PASS')
