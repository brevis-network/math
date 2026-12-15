"""Exact finite checks of the packing and group action in primitive-shells.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, isqrt, lcm, prod


def primes(B):
    return [a for a in range(2,B+1) if B%a==0 and
            all(a%i for i in range(2,isqrt(a)+1))]


def label(x, M, b):
    return tuple(sum(v*w for v,w in zip(row,x))%a for row,a in zip(M,b))


def multiply(z,u,b):
    return tuple(x*u%a for x,a in zip(z,b))


def order(z,b):
    return lcm(*(a//gcd(c,a) for c,a in zip(z,b)))


def record(x,z,b):
    B=lcm(*b)
    r=2 if B%2 else 4
    return (tuple(v%r for v in x),tuple(
        multiply(z,B//a,b)<multiply(z,-(B//a),b) for a in primes(B) if a!=2))


def lattice_tests():
    forms = (
        ((2,3), ((1,2),(2,1)), lambda x,y:x*x+y*y),
        ((4,15),((1,4),(3,5)),lambda x,y:x*x+x*y+y*y),
        ((3,5,7),((1,0,1),(1,1,0),(0,1,1)),lambda x,y,z:x*x+y*y+z*z+x*y+y*z),
        ((8,),((2,4,1),),lambda x,y,z:4*x*x+2*x*z+3*y*y+z*z),
        ((35,),((5,7),),lambda x,y:x*x+2*y*y),
        ((30,),((6,10,15),),lambda x,y,z:x*x+y*y+z*z),
        ((6,12),((1,0),(0,1)),lambda x,y:x*x+x*y+2*y*y),
        ((25,),((1,2,5,10),),lambda *x:sum(v*v for v in x)))
    pairs=0
    for b,M,Q in forms:
        B=lcm(*b)
        r=len(M[0])
        # A modest exhaustive box suffices for the displayed forms.  All
        # the matrices have Q(x) >= sum_i x_i^2/4 by completion of squares.
        box=product(range(-5,6),repeat=r)
        values=[(Q(*x),x,label(x,M,b)) for x in box]
        assert all(4*w>=sum(i*i for i in x) for w,x,_ in values)
        m=min(w for w,x,z in values if order(z,b)==B)
        assert m<9
        minimal=[(x,z) for w,x,z in values if w==m and order(z,b)==B]
        keys=[record(x,z,b) for x,z in minimal]
        assert len(keys)==len(set(keys))
        assert len(minimal)<=(2 if B%2 else 4)**r*2**len(primes(B))
        rows=Counter(z for _,z in minimal)
        units=[i for i in range(B) if gcd(i,B)==1]
        for a in units:
            orbit=[multiply(z,a,b) for z in rows]
            assert len(set(orbit))==len(rows)
            assert sum(rows.values())==len(minimal)
        for z in rows:
            assert len(set(multiply(z,a,b) for a in units))==len(units)
        grouped={}
        for w,x,z in values:
            if order(z,b)==B:
                grouped.setdefault(record(x,z,b),[]).append(x)
        for group in grouped.values():
            for x,y in combinations(group[:25],2):
                mid=tuple((a+c)//2 for a,c in zip(x,y))
                assert order(label(mid,M,b),b)==B
                assert 2*Q(*mid)<Q(*x)+Q(*y)
                pairs+=1
        print(f'Exponent {B}, rank {r}, minimum {m}, vectors {len(minimal)}, labels {len(rows)}')
    print(f'Equal-record pairs with primitive midpoints: {pairs}')
    assert gcd(11,15)==1 and gcd(6,15)>1 and gcd(2,4)>1


def support():
    # Include all coordinate shears mod 7, which do not arise from scalars.
    b=(7,7)
    vectors=list(product(range(7),repeat=2))
    primitive=[x for x in vectors if order(x,b)==7]
    table=Counter(((1,0),(0,1),(6,0),(0,6)))
    units=(1,2,4)
    checked=0
    for w in product(range(-1,2),repeat=5):
        if sum(w)==0: continue
        unions=set()
        for v in units:
            values={}
            for x,y in primitive:
                values[x,y]=sum(c*table[((v*(x+i*y))%7,(v*y)%7)] for i,c in enumerate(w))
            assert sum(values.values())==4*sum(w)
            unions.update(z for z,val in values.items() if val)
        R=len(units)*sum(c!=0 for c in w)
        assert len(units)<=len(unions)<=R*4
        assert all(multiply(z,t,b) in unions for z in unions for t in units)
        checked+=1
    print(f'Signed affine shears and joint scalar orbits: {checked}')


def mm(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*B)) for r in A)


def mv(A,v):
    return tuple(sum(a*x for a,x in zip(r,v)) for r in A)


def inverse(A):
    (a,b),(c,d)=A
    t=a*d-b*c
    return ((F(d,t),-F(b,t)),(-F(c,t),F(a,t)))


def exp_of(A):
    return lcm(*(x.denominator for r in inverse(A) for x in r))


def transfers():
    matrices=(((2,1),(0,3)),((1,-1),(4,1)),((2,2),(-2,2)),((3,1),(1,2)),((0,2),(3,0)))
    count=0
    for A,B,C in product(matrices,repeat=3):
        T=mm(mm(A,B),C)
        period=prod(map(exp_of,(A,B,C)))
        assert period%exp_of(T)==0
        for e in ((1,0),(0,1),(1,-1),(3,4)):
            h=tuple(period*i for i in e)
            for D in (A,B,C):
                h=mv(inverse(D),h)
                assert all(v.denominator==1 for v in h)
            assert h==mv(inverse(T),tuple(period*i for i in e)) and any(h)
            for U in (0,1,3,7):
                z=(2,-3)
                tops=[tuple(a+j*c for a,c in zip(z,h)) for j in range(-2*U-4,2*U+5)]
                assert len(set(tops))==len(tops)
                assert sum(max(map(abs,t))<=U for t in tops)<=2*U+1
                count+=1
    lines=0
    for b in range(2,101):
        l=-b
        support=range(b*(2*b+1))
        assert all(k>=0 and k+b*(2*l-1)<0 for k in support)
        assert l*(l-1)//2<=4*b*b and len(support)>=b*b
        lines+=len(support)
    print(f'Three-layer matrix, direction and radius tests: {count}, unpaired positions: {lines}')


if __name__=='__main__':
    lattice_tests()
    support()
    transfers()
