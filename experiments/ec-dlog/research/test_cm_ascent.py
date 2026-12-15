"""Check ascent by kernels on fixed tiny ordinary isogeny graphs.

The second half of each test pushes a small cyclic subgroup up from the
floor, and compares complete solution sets before and after every step.
"""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt
from itertools import product
from sage.all import GF,EllipticCurve,set_random_seed,PolynomialRing


@lru_cache(None)
def edges(E,l):
    return tuple(E.isogenies_prime_degree(l))


def dual_edge(iso,l):
    """The other l-torsion abscissas map to the dual kernel."""
    E=iso.domain()
    R=PolynomialRing(E.base_field(),'z')
    z=R.gen()
    curve=z**3+E.a4()*z+E.a6()
    full=curve if l==2 else R(E.division_polynomial(l))
    ker=R(iso.kernel_polynomial())
    div,rem=full.quo_rem(ker)
    assert not rem and div.degree()>0
    a=iso.x_rational_map()
    P,Q=R(a.numerator()),R(a.denominator())
    assert Q.gcd(div).degree()==0
    def kernel_image(phi):
        f=R(phi.kernel_polynomial())
        return sum(c*P**j*Q**(f.degree()-j) for j,c in enumerate(f.list()))%div
    good=[phi for phi in edges(iso.codomain(),l) if not kernel_image(phi)]
    assert len(good)==1
    return good[0]


def downward(iso,l):
    for g in range(1,16):
        E=iso.codomain()
        out=edges(E,l)
        if len(out)<l+1:return g
        rev=dual_edge(iso,l)
        iso=next(u for u in out if u is not rev)
    return 16


@lru_cache(None)
def at_height(E,l):
    if len(edges(E,l))<l+1:return 0
    return min(downward(f,l) for f in edges(E,l))


def test(p,D,l):
    E=EllipticCurve(GF(p),[1,0] if D==4 else [0,1])
    N=int(E.cardinality())
    t=p+1-N
    f=isqrt((4*p-t*t)//D)
    assert D*f*f==4*p-t*t
    height=0
    while f%l==0:
        height+=1
        f//=l
    assert height>0 and at_height(E,l)==height
    out=edges(E,l)
    jlist=Counter(i.codomain().j_invariant() for i in out)
    C=E
    for h in range(height,0,-1):
        iso=next(v for v in edges(C,l) if at_height(v.codomain(),l)==h-1)
        rev=dual_edge(iso,l)
        assert rev.codomain().is_isomorphic(C)
        C=iso.codomain()
    smooth=1
    while N%(smooth*l)==0:smooth*=l
    images={smooth*R for R in C.points()}
    assert len(images)==N//smooth
    P=max(images,key=lambda z:int(z.order()))
    order=int(P.order())
    assert gcd(order,l)==1
    tests=0
    for h in range(height):
        up=[i for i in edges(C,l) if at_height(i.codomain(),l)==h+1]
        assert len(up)==1
        iso=up[0]
        new={iso(R) for R in images}
        assert len(new)==len(images)
        a=P
        b=iso(P)
        assert int(b.order())==order
        before={i*a:i for i in range(order)}
        after={i*b:i for i in range(order)}
        for Q in images:
            assert before.get(Q)==after.get(iso(Q))
            tests+=1
        images=new
        C=iso.codomain()
        P=b
    assert C.is_isomorphic(E)
    print('p',p,'D',D,'ell',l,'height',height,'parallel',max(jlist.values()),
          'order',order,'comparisons',tests)
    edges.cache_clear()
    at_height.cache_clear()
    return height,tests


def local():
    # All non-scalar two by two matrices over three residue fields.
    count=0
    for l in (2,3,5):
        for a,b,c,d in product(range(l),repeat=4):
            if b==c==0 and a==d:continue
            lines=[(1,i) for i in range(l)]+[(0,1)]
            def stable(x,y):return (x*(c*x+d*y)-y*(a*x+b*y))%l==0
            keep=[w for w in lines if stable(*w)]
            assert len(keep)<=2
            if (a+d)%l==0 and (a*d-b*c)%l==0:
                assert len(keep)==1
            count+=1
    print("nonscalar matrices",count)


if __name__=='__main__':
    set_random_seed(53301)
    local()
    rows=[test(*case) for case in [(73,3,2),(193,4,2),(233,4,2),(439,3,3),
                                     (349,4,3),(101,4,5),(109,4,5)]]
    print("total ascending steps",sum(a for a,b in rows),
          "log or no-solution comparisons",sum(b for a,b in rows))
    print("PASS")
