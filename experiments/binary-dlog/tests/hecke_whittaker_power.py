"""An independent prime-square incidence test with q=128 and N=120.

Use one plane cubic |3O|, plus the tensor and Atkin-Lehner identifications.
No arithmetic in the test target field is done until after the solution.
Run with sage -python tests/hecke_whittaker_power.py
"""
from collections import Counter, defaultdict
from time import monotonic

from sage.all import EllipticCurve, GF, PolynomialRing, matrix, set_random_seed, vector

from hecke_whittaker_odd import Classes, cross, miller, norm3
from hecke_whittaker_completion import projectivity

start=monotonic()


def log(*parts):
    print(f"{monotonic()-start:.2f}s",*parts,flush=True)


def config():
    q,N,u = 128,120,18
    K=GF(q*q,"b")
    assert K.modulus().list()==[1,0,0,1,0,1,0,1,0,0,0,0,0,0,1]
    k=sorted((r for r in K if r**q==r),key=lambda r:r.to_integer())
    B,x,y,t=map(K.from_integer,[344,2026,5117,10048])
    assert B in k and x in k and y in k and t**q+t==1
    E=EllipticCurve(K,[1,0,0,0,B])
    Q=E(x,y)
    assert N*Q==0 and all((N//p)*Q!=0 for p in [2,3,5])
    X=EllipticCurve(K,[1,t*t+t,0,0,B])
    XQ=X(x,y+t*x)
    assert u*u%49==q%49 and pow(u,3,49)==1
    assert (q**N-1)%49==0 and (q**N-1)%343!=0
    assert (q**4-1)*(q**5-1)*N*(2*q+2-N)%7!=0
    H=[i*XQ for i in range(N)]
    points=X.points()
    O=X(0)
    T=[O]+[P for P in points if P!=0 and P[0]**q==P[0] and P[1]**q==P[1]]
    assert len(T)==2*q+2-N and len(points)==len(T)*N
    return q,N,u,K,k,Q,X,XQ,H,points,T


def incidence(cfg,modulus=49):
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    zero,one=K.zero(),K.one()
    x,h=XQ.xy()
    assert h**q+h==x
    flags=list(K)+[None]
    Z=next(B for B in T[1:] if 2*B==0)
    def ev(B):
        return (zero,zero,one) if B==0 else (one,B[0],B[1])
    def p(B):
        return None if B==0 else (B[1]+h**q)/(x*(B[0]+x))
    marks=[p(-B) for B in T]
    move=projectivity(marks,[p(-B+Z) for B in T],K)
    def W(z):
        return None if z is None else z**q+1/x
    assert all(W(p(B))==p(-B) for B in T)
    cls=Classes()
    for z in flags:
        cls.merge(("flag",z),("flag",W(z)))
        cls.merge(("flag",z),("flag",move(z)))
    for i,B in enumerate(T):
        cls.merge(("d",i),("d",T.index(-B)))
        cls.merge(("flag",marks[i]),("d",T.index(-2*B)))
    ids={}
    def idx(t):
        r=cls.leader(t)
        return ids.setdefault(r,len(ids))
    di=[idx(("d",i)) for i in range(len(T))]
    vi={z:idx(("flag",z)) for z in flags}
    assert len(set(di))==len(T)//2+1
    width=len(ids)
    log("columns",width,"rational columns",len(set(di)))
    # Each rational point determines a pencil of q+1 lines.
    roots=defaultdict(list)
    for i,B in enumerate(T):
        if not i:
            pencil=[(one,b,zero) for b in k]+[(zero,one,zero)]
        else:
            a,b=B.xy()
            pencil=[norm3((b+c*a,c,one)) for c in k]+[norm3((a,one,zero))]
        for s in pencil:
            roots[s].append(i)
    theta={}
    Hindex={tuple(h):i for i,h in enumerate(H)}
    for B in points:
        if B==0:
            continue
        Y=X(B[0]**q,B[1]**q)
        if B==Y or (B[0].to_integer(),B[1].to_integer()) > (Y[0].to_integer(),Y[1].to_integer()):
            continue
        s=cross(ev(B),ev(Y))
        assert len(roots[s])==1 and s not in theta
        j=Hindex[tuple(B-Y)]
        theta[s]=q*(2 if j%3==0 else -1)
    s0=norm3((x,one,zero))
    assert theta[s0]%modulus==(q*q+1)%modulus
    log("pencils",len(roots),"conjugate pairs",len(theta))
    rows=[dict(Counter(vi.values()))]
    for s,r in roots.items():
        if s==s0:
            continue
        a,b,c=s
        norm=(a+b*x+c*h)
        assert norm
        shift=b*h/x
        row=Counter(vi[(shift+z)/norm] for z in k)
        row[di[0]]+=1-q if not c else 1
        if s in theta:
            row[di[r[0]]]-=theta[s]
        elif len(r)==1:
            assert 3*T[r[0]]==0
            row[di[r[0]]]-=2*q
        elif len(r)==2:
            repeated=T.index(-T[r[0]]-T[r[1]])
            assert repeated in r
            y=r[1] if repeated==r[0] else r[0]
            row[di[y]]-=q
        else:
            assert len(r)==3
        rows.append({i:a%modulus for i,a in row.items() if a%modulus})
    log("rows",len(rows))
    return width,di,rows


def hensel(width,di,rows):
    """Certify the rank modulo 7, lift one nullvector modulo 49."""
    F=GF(7)
    A=matrix(F,len(rows),width,sparse=False)
    for i,row in enumerate(rows):
        for j,r in row.items():
            A[i,j]=r
    log("built matrix",type(A))
    basis=A.right_kernel_matrix()
    log("rank mod 7",width-basis.nrows(),"kernel dimension",basis.nrows())
    assert basis.nrows()==1
    v=list(map(int,basis[0]))
    def res(v):
        return [sum(v[i]*r for i,r in row.items()) for row in rows]
    errs=res(v)
    assert all(e%7==0 for e in errs)
    rhs=vector(F,[-e//7 for e in errs])
    corr=A.solve_right(rhs)
    sol=[x+7*int(y) for x,y in zip(v,corr)]
    assert all(e%49==0 for e in res(sol))
    delta=[sol[i] for i in di]
    assert any(v%7 for v in delta)
    log("lifted all equations to modulus 49. First ten rational derivatives",delta[:10])
    return delta


def absolute_root(K,r):
    """Construct the field from the product of the binary conjugates."""
    a=z=r
    for i in range(K.degree()-1):
        z=z.map_coefficients(lambda c:c*c)
        a*=z
    assert all(c==0 or c==1 for c in a)
    p=PolynomialRing(GF(2),"x")([int(c) for c in a])
    assert p.degree()==K.degree()*r.degree() and p.is_irreducible()
    L=GF(2**p.degree(),"w",modulus=p)
    w=L.gen()
    for root in K.modulus().change_ring(L).roots(multiplicities=False):
        emb=K.hom([root],L)
        if sum(emb(c)*w**i for i,c in enumerate(r))==0:
            return L,w,emb
    raise AssertionError("no compatible quadratic embedding")


def field_point(cfg):
    """Find x(P) from a degree-60 factor over the quadratic base."""
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    x,y=Q.xy()
    Z=PolynomialRing(K,"Z").gen()
    s2=(Z**(q+1)+x*x+y)/x
    s=Z**q+Z+x+s2
    factors=(s*s+s2).factor()
    r=next(f for f,e in factors if f.degree()==N//2)
    L,w,emb=absolute_root(K,r)
    assert L.degree()==840
    f=EllipticCurve(L,[1,0,0,0,emb(Q.curve().a6())])
    x,y=map(emb,Q.xy())
    Y=(w**q+w+x+(w**(q+1)+x*x+y)/x)*(w+x)+y
    P=f(w,Y)
    assert f(w**q,Y**q)==P+f(x,y)
    log("binary degree",L.degree(),"and Frobenius(P)=P+Q verified")
    return P,emb


def verify(cfg,delta):
    q,N,u,K,k,Q,X,XQ,H,points,T=cfg
    P,emb=field_point(cfg)
    m=(q**N-1)//49
    powers=[(P[0]+emb(Y[0]))**m for Y in T[1:]]
    weights=[(delta[T.index(-2*Y)]+delta[T.index(2*Y)]-2*delta[0])%49
             for Y in T[1:]]
    i=next(j for j,c in enumerate(weights) if c%7)
    base=powers[i]**pow(weights[i],-1,49)
    assert base**49==1 and base**7!=1
    assert all(base**r==v for r,v in zip(weights,powers))
    log("verified",len(powers),"anti-rational points mod 49,",
        sum(v**7!=1 for v in powers),"of exact order 49")
    # Pick one point in each fibre of psi over the rational places.
    t=(Q[1]+XQ[1])/Q[0]
    assert t**q+t==1
    F=P.curve()
    seen=set()
    order=N*len(T)
    assert order%7
    # Also test d_O with a nonzero lift, so the coefficient u^(-2)-1
    # is a unit rather than zero.
    for U in [XQ]+list(points):
        if U==0:
            continue
        Uq=X(U[0]**q,U[1]**q)
        i=T.index(-Uq-U)
        if i in seen:
            continue
        seen.add(i)
        j=H.index(U-Uq)
        if i==0:
            assert j==2
        x,y=emb(U[0]),emb(U[1]+t*U[0])
        V,Vq=F(x,y),F(x**q,y**q)
        fm=miller(P,V,order)*miller(P,Vq,order)
        weight=(delta[i]*pow(u,-j,49)-delta[0])%49
        assert fm**m==base**(2*order*weight)
        if len(seen)==len(T):
            break
    assert len(seen)==len(T)
    log("verified all",len(seen),"rational derivatives mod 49")


if __name__=="__main__":
    set_random_seed(5541)
    cfg=config()
    delta=hensel(*incidence(cfg))
    verify(cfg,delta)
