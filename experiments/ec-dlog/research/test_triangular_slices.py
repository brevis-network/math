"""Sparse divisor corrections, interval bulk, and independence of the cone sign."""
from collections import Counter
from math import isqrt
from test_centered_cone import direct,term,tri,sign,ceil


def divisors(d):
    assert d
    for j in range(1,isqrt(abs(d))+1):
        if d%j:continue
        yield j
        yield -j
        if j*j!=abs(d):
            yield abs(d)//j
            yield -abs(d)//j


def sparse(b,E):
    f=Counter()
    H=(1+isqrt(8*E+1))//2
    if H*(H-1)==2*E:
        for w in range(b*(1-H),b*H):f[w]=sign(1-H)
    for i in range(1-H,H+1):
        d=2*E-i*(i-1)
        if d<=0:continue
        for j in divisors(d):
            z=d//j-j-1
            if z%2:continue
            k=z//2
            w=b*i+k
            assert term(b,w,i,j)==E
            f[w]+=sign(i+j)*(int(j>=0)-int(k<0))
    return {w:c for w,c in f.items() if c}


def exceptional(b,h):
    bad=set()
    for i in range(-2*h,2*h+1):
        d=(h-i)*(h+i-1)
        if not d:continue
        for j in divisors(d):
            z=d//j-j-1
            if z%2==0:
                w=b*i+z//2
                assert term(b,w,i,j)==tri(h)
                bad.add(w)
    return bad


def descend(b,h,w,i,j):
    D=b*b-1
    W=2*w-b+1
    count=0
    while True:
        x=D*(2*i-1)-b*W
        y=2*D*j-W
        assert term(b,w,i,j)==tri(h)
        assert x*x+y*y-2*b*x*y>0
        assert 8*abs(w-b*i)>=b*h
        if x*y<=0:break
        count+=1
        if abs(x)>abs(y):
            i=1+2*b*j-i
            assert abs(D*(2*i-1)-b*W)<abs(x)
        else:
            j=-1-2*w+2*b*i-j
            assert abs(2*D*j-W)<abs(y)
    assert i in (1-h,h) and j in (0,2*b*i-2*w-1)
    return count


def check(b,H):
    maxE=tri(H)
    f=direct(b,maxE)
    other=good=hits=descents=0
    for E in range(maxE+1):
        g=sparse(b,E)
        assert all(f.get((E,w))==z for w,z in g.items())
        other+=len(g)
    assert other==len(f)
    for h in range(8,H+1):
        bad=exceptional(b,h)
        R=b*h//8
        for w in range(ceil(b-1-R,2),(b-1+R)//2+1):
            if w in bad:continue
            good+=1
            assert f[tri(h),w]==sign(1-h)
            # No sign constraints. Solve the quadratic in j exactly.
            for i in range(-4*h,4*h+1):
                k=w-b*i
                delta=(2*k+1)**2+4*(h-i)*(h+i-1)
                if delta<0:continue
                a=isqrt(delta)
                if a*a!=delta:continue
                for v in {a,-a}:
                    j=(v-2*k-1)//2
                    descents+=descend(b,h,w,i,j)
                    hits+=1
            # Exercise reduction beyond the finite box as well.
            i,j=h,0
            for _ in range(8):
                j=-1-2*w+2*b*i-j
                i=1+2*b*j-i
            descents+=descend(b,h,w,i,j)
            hits+=1
    return maxE+1,other,good,hits,descents


if __name__=='__main__':
    assert sorted(w for w in exceptional(8,8) if 0<=w<8)==[0,3,4,7]
    # At |i| <=16 and w=2 the second root has absolute value <=261.
    assert [(i,j,2-8*i) for i in range(-16,17) for j in range(-261,262)
            if term(8,2,i,j)==28]==[(-7,-117,58),(-7,0,58),(8,0,-62),(8,123,-62)]
    totals=[0]*5
    for b,H in [(8,10),(11,15),(16,18),(17,15),(23,12),(37,18)]:
        a=check(b,H)
        print("b",b,"H",H,"rows, coefficients, regular w, integer solutions, reduction steps",a)
        totals=[i+j for i,j in zip(totals,a)]
    print('totals',totals)
    for h in [32,64,128,256,512]:
        b=h
        R=b*h//8
        n=(b-1+R)//2-ceil(b-1-R,2)+1
        e=sum(1 for w in exceptional(b,h) if abs(2*w-b+1)<=R)
        print("H",h,"central positions",n,"excluded",e,"certified",n-e)
    print('PASS')
