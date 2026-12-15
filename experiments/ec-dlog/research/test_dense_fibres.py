"""Small-field tests of fibre-centre.md and dense-fibres.md, without any logarithm solver."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from sage.all import GF, matrix, PolynomialRing, set_random_seed
from test_overlap_fibres import frob, polynomials, schedule


def linear_space(p,m,h,e):
    assert 1<=h<m and 2<=e<=m-2
    F=GF(p**m,'a')
    a=F.gen()
    b=a**(p**e)
    assert a!=b
    P=GF(p)
    def rank(values):
        return matrix(P,[list(x._vector_()) for x in values]).rank()
    basis=[a**i for i in range(h)]
    vectors=[F.from_integer(i) for i in range(p**h)]
    assert rank(basis)==h
    assert all(x**(p**e)==x.polynomial()(b) for x in vectors)
    coords=[a,a**p,b,b**p]
    assert len(set(coords))==4
    checked=0
    low=h
    # Compare the lower bound for the rank with the exact rank over the prime field.
    for mask in range(1,16):
        args=[i for i in range(4) if (mask>>i)&1]
        for rep in range(14):
            c=[(a+i+1)**rep for i in args]
            if rep==13:  # Vandermonde weights kill the first t-1 powers.
                c=[1/prod(coords[i]-coords[j] for j in args if i!=j)
                   if len(args)>1 else F.one() for i in args]
            d=rank([sum(y*coords[i]**j for y,i in zip(c,args)) for j in range(h)])
            assert d>=h//len(args)
            if rep==13: assert d<=max(0,h+1-len(args))
            checked+=1
            low=min(low,d)
    # The set y=x^2+c is irreducible and has no nontrivial translation fixing it.
    groups=Counter(x**(p**e)-x*x for x in vectors)
    for count in groups.values():
        assert count*(count-1)<=len(vectors)-1
    print(f'Graph {p}^{m}, h={h}, e={e}: {checked} linearized maps, min rank {low}, '
          f'peak on a translated parabola {max(groups.values())}/{len(vectors)}')


def elementary(w):
    f=[1]
    for v in w:
        f=[x+v*y for x,y in zip(f+[0],[0]+f)]
    return f


def mixed(p,m,J,d):
    F=GF(p**m,'a')
    aa=F.gen()
    q=int(F.order())
    A=aa
    B=aa**2+1
    f,make=polynomials(F,A,B)
    assert f.discriminant()
    X=f.parent().gen()
    a,k,h=schedule(m,J,d)
    for i in range(1,min(q,200)):
        r=F.from_integer(i)
        D,R=make(r)
        if not r or D.degree()!=1 or f.gcd(D)!=1 or not R.discriminant() or not R(1): continue
        forms=[frob(R,p**((-v)%m)) for v in a]
        if any(hh.gcd(gg)!=1 for hh,gg in combinations(forms,2)): continue
        break
    else:raise AssertionError('centre missing')
    fibre=Counter()
    for x in F:
        if D(x) and f(x) and f(x).is_square():fibre[f(x)/D(x)]+=2
    dist=Counter()
    checked=0
    for u in F:
        if not u or u==1 or any(not z(u) for z in forms):
            t=(0,)*J
        else:
            t=tuple(fibre[u**(p**j)] for j in a)
            for j,count in zip(a,t):
                g=f-u**(p**j)*D
                P=g.gcd(pow(X,q,g)-X).gcd(pow(f,(q-1)//2,g)-1)
                assert 2*P.degree()==count
                checked+=1
        dist[t]+=1
    moments=[]
    for mask in range(1<<J):
        M=sum(occ*prod(t[i] for i in range(J) if (mask>>i)&1) for t,occ in dist.items())
        moments.append(Q(int(M),q))
    joint=Counter()
    all_w=0
    coeff=[0]*(J+1)
    for (t,times),(v,other) in product(dist.items(),repeat=2):
        vec=[x*y for x,y in zip(t,v)]
        assert all(0<=x<=36 for x in vec)
        Z=sum(bool(x) for x in vec)
        W=prod(72-x for x in vec)
        assert W*2**Z>=72**J
        all_w+=W*times*other
        joint[Z]+=times*other
        for i,k0 in enumerate(elementary(vec)):coeff[i]+=k0*times*other
    for j,c in enumerate(coeff):
        assert Q(c,q*q)==sum(y*y for i,y in enumerate(moments) if i.bit_count()==j)
    assert sum(joint.values())==q*q
    exact=sum(Q(-1,72)**i.bit_count()*z*z for i,z in enumerate(moments))
    assert Q(all_w,q*q*72**J)==exact
    print(f'Coverage {p}^{m}, J={J}: gcd checks {checked}, parameters {q}, moment identities {J+1}, '
          f'shared columns {sorted(joint.items())}')


def main():
    set_random_seed(20261215)
    for args in [(5,9,5,4),(7,8,4,3),(11,7,3,2),(13,9,3,7)]:
        linear_space(*args)
    for args in [(5,3,3,1),(7,3,3,1),(5,4,4,2),(5,5,5,1)]:
        mixed(*args)
    assert 32*71**256<72**256
    assert all(comb(256*s,s)<2**(10*s) for s in range(1,100))
    print('Verified the two exponential factors and 99 subset bounds.')


if __name__=='__main__':
    main()
