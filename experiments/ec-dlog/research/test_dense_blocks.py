"""Finite models for the stopping argument and the higher moment test."""
from fractions import Fraction as F
from collections import Counter
from itertools import product, combinations
from math import prod, factorial


def stop():
    for pool, cut in [((5,7,11,13),45), ((11,13,17,19,23),2100), ((5,7,11,13,17,19),9700)]:
        H=sum((F(1,p) for p in pool),F())
        groups=Counter()
        counts=Counter()
        total=F()
        def next_prime(d,pr,mult,k):
            nonlocal total
            if d>=cut:
                total+=pr
                assert cut<=d<cut*max(pool)
                if not mult:
                    g=(k,d.bit_length())
                    groups[g]+=pr
                    counts[g,d]+=1
                return
            for p in pool:
                next_prime(d*p,pr/p/H, mult or d%p==0,k+1)
        next_prime(1,F(1),False,0)
        assert total==1 and groups
        for g,mass in groups.items():
            k=g[0]
            reciprocal=sum(F(1,d) for (h,d) in counts if g==h)
            assert reciprocal*factorial(k)>=mass*H**k
            assert all(x<=factorial(k) for (h,d),x in counts.items() if h==g)
        print(f'First crossing of {cut}: {len(groups)} length/band pairs, {len(counts)} different squarefree products')


def mul4(a,b):
    # GF(4), with z^2=z+1. Both inputs are two-bit integers.
    return ((a*(b&1)) ^ (((a<<1) ^ (7 if a>=2 else 0)) if b&2 else 0))


def mul16(a,b):
    # GF(16) from GF(4) by using w^2=w+z.
    x,y=a&3,a>>2
    u,v=b&3,b>>2
    return (mul4(x,u)^mul4(mul4(y,v),2)) + 4*(mul4(x,v)^mul4(y,u)^mul4(y,v))


def interpolation():
    assert 2^mul4(2,2)==1
    assert all(mul4(a,a)^a!=2 for a in range(4))
    table=[[mul16(a,b) for b in range(16)] for a in range(16)]
    assert all(sorted(row)==list(range(16)) for row in table[1:])
    # Test the rank of each four-position restriction by elimination.
    inv=[0]+[table[i].index(1) for i in range(1,16)]
    V=[[1,x,table[x][x],table[table[x][x]][x]] for x in range(16)]
    for idx in combinations(range(16),4):
        mat=[V[j][:] for j in idx]
        for col in range(4):
            pos=next(i for i in range(col,4) if mat[i][col])
            mat[col],mat[pos]=mat[pos],mat[col]
            mat[col]=[table[c][inv[mat[col][col]]] for c in mat[col]]
            for i in range(col+1,4):
                mat[i]=[a^table[b][mat[i][col]] for a,b in zip(mat[i],mat[col])]
        assert prod(mat[j][j] for j in range(4))==1
    # The 16 sampled points use only four independent coefficients.
    counts=Counter()
    for coeff in product(range(16),repeat=4):
        hit=0
        for row in V:
            z=coeff[0]^table[row[1]][coeff[1]]^table[row[2]][coeff[2]]^table[row[3]][coeff[3]]
            hit+=z<5
        counts[hit]+=1
    assert sum(counts.values())==16**4
    t=2
    for d in range(1,2*t+1):
        actual=sum(F((a-5)**d*m,16**4) for a,m in counts.items())
        from math import comb
        direct=sum(comb(16,j)*(j-5)**d*F(5,16)**j*F(11,16)**(16-j) for j in range(17))
        assert direct==actual
    assert actual<=t*(2*t)**(2*t)*5**t
    assert counts[0]*5**(2*t) <= 16**4*actual
    print(f'GF(16): 1820 Vandermonde restrictions, {16**4} seeds, {counts[0]} missed sets, fourth central moment {actual}')


def exponents():
    for j in range(101):
        a=F(2,5)+F(j,1000)
        b=1-a/2
        s=1-3*a/2
        h=3*a/2
        assert h+s==1 and 3*b==2+s and 2*h==3*a and h<=b
        assert s<=a and b/2<=a
        assert ((a==F(2,5))==(b/2==a))
        if j:
            assert b*2<1+h  # the threshold can be narrower than standard deviation
    assert F(80000-2,300)>100
    print('Checked 101 choices of alpha and the higher moment safety margin.')


if __name__=='__main__':
    stop()
    interpolation()
    exponents()
