"""A common t-degree, short unrestricted triples, and signed cone obstructions."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
from test_centered_cone import direct,sign,term,tri


@lru_cache(None)
def triangles(R):
    # Hadamard lift of a four-square partition of 2R+1
    assert R>=0
    m=2*R+1
    pairs={}
    for i in range(isqrt(m)+1):
        for j in range(isqrt(m-i*i)+1):
            z=i*i+j*j
            if m-z in pairs:
                u,v=pairs[m-z]
                H=i+j+u+v,i+j-u-v,i-j+u-v,i-j-u+v
                assert all(x%2 for x in H) and sum(x*x for x in H)==8*R+4
                a=tuple((1+abs(x))//2 for x in H)
                assert sum(map(tri,a))==R
                return a
            pairs[z]=(i,j)
    raise ArithmeticError(R)


def lift(bs,ws,E,shift=0):
    d=len(bs)
    assert d>=4 and len(ws)==d
    rows=[]
    R=E
    for b,w in zip(bs,ws):
        i,k=divmod(w,b)
        i+=shift
        k-=b*shift
        D=b*b-1
        W=2*w-b+1
        X=D*(2*i-1)-b*W
        base=tri(i)-tri(k+1)
        assert 8*base*D==W*W-X*X
        rows.append((b,w,i,k,base))
        R-=base
    assert 0<=R<=E+sum(tri(row[3]+1) for row in rows)
    deg=0
    mass=1
    negative=False
    for a,(b,w,i,k,base) in zip(triangles(R)+(0,)*(d-4),rows):
        nu=a-k-1
        e=term(b,w,i,nu)
        assert w==b*i+k and e==base+tri(a)
        assert abs(nu)<=abs(k)+2+isqrt(2*R)
        if shift==0:
            assert 0<=k<b and abs(i)<=2+isqrt(2*E+1)
        if e<0:negative=True
        mass*=sign(i+nu)*(int(nu>=0)-int(k<0))
        deg+=e
    assert deg==E
    return mass,negative


def products(bs,K):
    result={(0,()):1}
    for b in bs:
        row=direct(b,K)
        nxt=Counter()
        for (e,U),u in result.items():
            for (f,w),v in row.items():
                if e+f<=K:nxt[e+f,U+(w,)]+=u*v
        result={lab:c for lab,c in nxt.items() if c}
    return result


def cones(b,w,K):
    J=1+isqrt(2*K)
    for l,nu in product(range(-J,J+1),repeat=2):
        k=w-b*l
        a=sign(l+nu)*(int(nu>=0)-int(k<0))
        if a:
            e=term(b,w,l,nu)
            if e<=K:yield e,k,l,nu,a


def frozen(b,h,m,r):
    # First axis is free. Each other axis is isolated at its leading term.
    e=tri(h+1)
    u=tri(m+1)
    assert 0<e<b//8 and (b+7)//8<=m<=b//4 and 3*b<=8*r<=5*b
    frozen=list(cones(b,r-b*m,u+e))
    assert frozen==[(u,r,-m,0,sign(m))],frozen
    free=list(cones(b,r,e))
    assert free==[(tri(j+1),r+b*j,-j,0,sign(j)) for j in range(h,-1,-1)]
    bs=[b]*4
    ws=[r]+[r-b*m]*3
    mass,neg=lift(bs,ws,e+3*u)
    assert not mass
    return len(free),r+b*h,neg


def run():
    stats=Counter()
    for bs,K in [((2,2,2,2),9),((2,3,4,5),6),((3,3,3,3),8),((2,2,3,3,4),5)]:
        results=products(bs,K)
        group=Counter()
        for (e,ws),c in results.items():
            mass,neg=lift(bs,ws,e)
            group['nonzero']+=1
            group['outside cone']+=int(not mass)
            group['some negative degree']+=int(neg)
            group['wrong mass']+=int(mass!=c)
            for s in [-1,1]:
                lift(bs,ws,e,s)
                group['alternate lifts']+=1
        print("b",bs,"K",K,dict(sorted(group.items())))
        stats.update(group)
    print("all",dict(sorted(stats.items())))
    assert stats['some negative degree'] and stats['outside cone']
    # At t^0 the last-coordinate example has constant coefficient 1 whereas
    # nonnegative canonical k alone does not recover it.
    assert products([3]*4,0)[0,(0,0,0,1)]==1
    assert lift([3]*4,[0,0,0,1],0)[0]==0
    for b in [64,65,127,128,257,512,1024]:
        h=isqrt(b)//3
        n=neg=0
        for m in sorted({(b+7)//8,b//5,b//4}):
            for r in sorted({(3*b+7)//8,b//2,5*b//8}):
                count,L,j=frozen(b,h,m,r)
                n+=1
                neg+=int(j)
                assert count==h+1 and L>=b*h
        print("b",b,"h",h,"frozen cases",n,"min long k",(3*b+7)//8+b*h,
              "canonical negative degree",neg)
    for R in range(4097):triangles(R)
    print("Hadamard check 0..4096")
    print('PASS')


if __name__=='__main__':run()
