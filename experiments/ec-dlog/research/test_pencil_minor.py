"""A single simple branch of a plane pencil tests geometric irreducibility."""
from sage.all import GF, PolynomialRing, matrix, set_random_seed
from test_pencil_search import irreducible


def check(p,d,inseparable_terms=False):
    K=GF(p)
    A=PolynomialRing(K,'a')
    a=A.gen()
    S=PolynomialRing(A,'t')
    t=S.gen()
    P=PolynomialRing(K,names=('x','y'))
    x,y=P.gens()
    # All d roots along the common line are rational and simple.
    def value(x,t,a):
        g=1
        for i in range(d):
            g*=x-i
        z=a*t
        if inseparable_terms:
            return g+(z-t)**p+(z-t)*x
        return g+(z-t)*(t-1)+z**2-t**2

    N=d*(d-1)
    r=S.zero()
    u=K.prod(-K(i) for i in range(1,d))
    for j in range(1,N+1):
        r-=t**j*(S(value(r,t,S(a)))[j]/u)
        assert r[j].degree()<=j
    assert S(value(r,t,S(a))).truncate(N+1)==0
    rows=[]
    for i in range(d):
        for j in range(d-i):
            z=t**j*r**i
            rows.append([z[b] for b in range(N+1)])
    M=matrix(A,rows)
    piv=M.change_ring(A.fraction_field()).pivots()
    assert len(piv)==len(rows)
    D=M.matrix_from_columns(piv).det()
    assert D and D.degree()<=N*len(rows)
    bad=set()
    for v in K:
        f=value(x,y,v)
        assert f.degree()==d
        ok=irreducible(f)
        H=matrix(K,[[c(v) for c in row] for row in rows])
        assert ok==(H.rank()==len(rows))
        if not ok:
            bad.add(v)
            assert not D(v)
    assert 1 in bad
    print('p=%d degree=%d precision=%d columns=%d minor_degree=%d bad=%d'%
          (p,d,N+1,len(rows),D.degree(),len(bad)))


if __name__=='__main__':
    set_random_seed(67883)
    for row in ((7,3),(7,4),(7,5),(11,6),(5,5,True),(7,7,True)):
        check(*row)
    print('PASS')
