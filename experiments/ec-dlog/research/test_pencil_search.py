"""Independent finite checks of a common squarefree line and the trace pencil."""
from itertools import product
from sage.all import GF, PolynomialRing, matrix, set_random_seed


def irreducible(f):
    L=list(f.factor())
    return len(L)==1 and L[0][1]==1


def exps(h,d):
    if h==0:
        if d==0:yield ()
        return
    for j in range(d+1):
        for z in exps(h-1,d-j):
            yield (j,)+z


def syzygy(f,g):
    P=f.parent()
    xs=P.gens()
    def mon(e):
        a=P.one()
        for x,j in zip(xs,e):a*=x**j
        return a
    rows=[(mon(e)*base).dict() for base,deg in ((f,g.degree()),(g,f.degree()))
          for d in range(deg) for e in exps(len(xs),d)]
    keys=sorted(set().union(*rows))
    return matrix(P.base_ring(),[[r.get(k,0) for k in keys] for r in rows]).rank()<len(rows)


def hensel_obstruction(f,roots):
    K=f.base_ring()
    R=PolynomialRing(K,'X')
    X=R.gen()
    P=f.parent()
    x=P.gen(0)
    d=len(roots)
    h=P.ngens()-1
    ff=R(f(X,*([0]*h)))
    assert ff==R.prod(X-r for r in roots)
    bad=set()
    counts=[]
    for mask in range(1,2**d-1):
        a=R.prod(X-r for i,r in enumerate(roots) if (mask>>i)&1)
        b=ff//a
        A=P(a(x))
        B=P(b(x))
        inv=b.inverse_mod(a)
        for j in range(1,d+1):
            rows={}
            for m,c in (f-A*B).dict().items():
                if sum(m[1:])!=j:continue
                tag=tuple(m[1:])
                rows[tag]=rows.get(tag,R.zero())+c*X**m[0]
            for tag,g in rows.items():
                u=inv*g%a
                v=(g-u*b)//a
                assert u.degree()<a.degree() and v.degree()<b.degree() and u*b+v*a==g
                mon=P.one()
                for y,e in zip(P.gens()[1:],tag):mon*=y**e
                A+=mon*u(x)
                B+=mon*v(x)
        E=A*B-f
        assert E and all(sum(m[1:])>d for m in E.dict())
        off=[v for v in K if not E(x,P.gen(1),v*P.gen(1))]
        assert len(off)<=2*d
        counts.append(len(off))
        bad.update(off)
    return bad,sum(counts)


def trial(p,d):
    K=GF(p)
    P=PolynomialRing(K,names=('x','y','z'))
    x,y,z=P.gens()
    roots=[K(i) for i in range(d)]
    f=P.prod(x-i for i in roots)+(z-y)*(y-1)+z**2-y**2
    # Fixed a unit-root squarefree section at y=z=0.
    assert irreducible(f)
    fx=f.derivative(x)
    assert not syzygy(f,fx)
    assert syzygy(f*(y+1),fx*(y+1))
    bad,inc=hensel_obstruction(f,roots)
    true={a for a in K if not irreducible(f(x,y,a*y))}
    # All roots of the line polynomial are rational and simple.
    assert bad==true and K.one() in bad
    print('p=%d degree=%d subsets=%d obstruction_hits=%d bad_planes=%d'%
          (p,d,2**d-2,inc,len(bad)))


def trace(k,h):
    q=k**h
    K=GF(k)
    L=GF(q**3,name='a')
    x0=L.multiplicative_generator()
    xs=[x0**(q**j) for j in range(3)]
    lam=(xs[0]-xs[2])/(xs[1]-xs[2])
    D=PolynomialRing(L,names=('x','y'))
    P=PolynomialRing(K,names=('x','y'))
    x,y=D.gens()
    g=x0**(1+q+q*q)
    assert g**q==g
    for j in range(1,10):
        prod=matrix(D,[[0,1],[-1,1]])
        # A plane in the h-dimensional descent of the pole, with independent directions.
        b,c,e=g**(2*j+1),g**j,L.one()
        for i in reversed(range(h)):
            t=k**i
            u=b**t+c**t*x+e**t*y
            r,s,z0=[w**t for w in xs]
            z=(u-r)*(s-z0)
            w=(u-z0)*(s-r)
            f=lam**t*z*z-(w-z)**2
            V=matrix(D,[[lam**t*z**2*w**2,z*z*f-2*lam**t*z**3*w],
                        [f*w**2,-lam**t*z**2*w**2]])
            prod=prod*V
        value=prod.trace()
        if value.degree()!=4*h:continue
        c=next(iter(value.dict().values()))
        assert all((a/c)**k==a/c for a in value.dict().values())
        fp=P({m:K(int(a/c)) for m,a in value.dict().items()})
        assert fp.degree()==4*h
        if not irreducible(fp):continue
        dx,dy=fp.derivative(P.gen(0)),fp.derivative(P.gen(1))
        smooth=sum(1 for a,b in product(K,repeat=2)
                   if not fp(a,b) and (dx(a,b) or dy(a,b)))
        if smooth:
            print('trace k=%d h=%d degree=%d smooth_points=%d absolutely_irreducible=True'%
                  (k,h,fp.degree(),smooth))
            return
    raise AssertionError((k,h))


if __name__=='__main__':
    set_random_seed(73521)
    for row in ((7,3),(11,4),(7,5),(13,6)):
        trial(*row)
    for row in ((5,5),(7,5),(11,6)):
        trace(*row)
    print('PASS')
