"""Geometric kernels and independent torsion certificates on tiny curves.

For each model the base field has no nonzero rational point of order l.
Use all geometric l-torsion, descend the kernel polynomial of every stable
line and compare with Sage's prime degree list. Check the two global
relations of cm-cyclotomic.md on a separate set of torsion points.
"""
from sage.all import EllipticCurve,GF,PolynomialRing,set_random_seed
from math import isqrt,prod


def extdeg(E,l):
    # Only select the ambient test fields this way. Completeness is
    # checked by counting points in the actual division polynomial.
    p=int(E.base_field().cardinality())
    t=p+1-int(E.cardinality())
    r,s=1,0
    for k in range(1,1+l**4):
        r,s=-p*s%l,(r+t*s)%l
        if r==1 and not s:return k
    raise AssertionError('bad torsion field')


def torsion(E,l):
    p=int(E.base_field().cardinality())
    d=extdeg(E,l)
    F=GF(p**d,'u')
    C=E.change_ring(F)
    pts=[C(0)]
    for x in C.division_polynomial(l).roots(multiplicities=False):
        pts+=C.lift_x(x,all=True)
    assert len(set(pts))==len(pts)==l*l and all(not l*T for T in pts)
    return C,pts,d


def frob(R,p):
    return R.curve()(R[0]**p,R[1]**p) if R else R


def stable(E,l):
    C,pts,d=torsion(E,l)
    p=int(E.base_field().cardinality())
    assert all(frob(R,p)!=R for R in pts if R)
    lines={frozenset(i*R for i in range(1,l)) for R in pts if R}
    assert len(lines)==l+1
    R0=PolynomialRing(E.base_field(),'x')
    R=PolynomialRing(C.base_field(),'x')
    x=R.gen()
    kernels=set()
    for line in lines:
        if any(frob(T,p) not in line for T in line):continue
        f=prod(x-a for a in {Q[0] for Q in line})
        assert all(c==c**p for c in f.list())
        g=R0([E.base_field()(c) for c in f.list()])
        kernels.add(g)
    assert kernels=={R0(a.kernel_polynomial()).monic() for a in E.isogenies_prime_degree(l)}
    return sorted(kernels,key=lambda g:tuple(map(int,g.list()))),d


def test(p,A,B,D,primes):
    E=EllipticCurve(GF(p),[A,B])
    t=p+1-int(E.cardinality())
    l=(D+1)//4
    v=isqrt((4*p-t*t)//D)
    assert 4*p-t*t==D*v*v and p!=l and E.cardinality()%l!=0
    kernels,d=stable(E,l)
    tests=[torsion(E,h) for h in primes]
    count=0
    good=0
    bad=0
    for ker in kernels:
        phi=E.isogeny(ker)
        for iso in phi.codomain().isomorphisms(E):
            alpha=iso*phi
            for w in (v,-v):
                a,b=(t-2-w)//2,-w
                bound=max(4*(p+1+a*a+b*b*l),3*(2*l*l+l))
                assert prod(primes)**2>bound
                if a-b*alpha.scaling_factor()!=-1:
                    bad+=1
                    continue
                ok=True
                for C,pts,degree in tests:
                    def f(R):
                        if not R:return R
                        return C(alpha._eval(R))
                    for R in pts:
                        Z=f(R)
                        if frob(R,p)-R-a*R+b*Z or f(Z)-Z+l*R:
                            ok=False
                        count+=1
                if ok:
                    assert all(a*T==alpha(b*T) for T in E.points())
                    good+=1
                else:bad+=1
    assert good==2 and bad>0
    print('p',p,'D',D,'l',l,'extension',d,'lines',l+1,
          'stable',len(kernels),'accepted',good,'rejected',bad,'torsion tests',count)
    return count


if __name__=='__main__':
    set_random_seed(149)
    cases=[(37,23,1,11,(3,5,7)),(7,1,6,19,(3,5)),(61,44,14,19,(5,7)),
           (13,5,4,43,(3,11)),(23,22,19,43,(3,11))]
    print('total',sum(test(*args) for args in cases))
    print('PASS')
