"""Projective comparison in the absence of a true-order promise."""
from itertools import product
from math import prod
from sage.all import GF,EllipticCurve,PolynomialRing,set_random_seed
from test_kernel_oracle import normalizer,rank_two,table
from test_order_reflection import norm_vector
from test_theta_projection import divs


def setup(row):
    p,a,b,x,y,r=row
    S=PolynomialRing(GF(p),'X')
    X=S.gen()
    f=X**3+a*X+b
    m=max(g.degree() for g,_ in f.factor())
    K=GF(p**(2*m),'z')
    E=EllipticCurve(K,[a,b])
    P=E(x,y)
    assert P.order()==r
    roots=sorted(f.change_ring(K).roots(multiplicities=False),key=str)
    return E,P,roots


def coordinates(P,roots,M,a,T=None,u=None):
    K=P.base_ring()
    A=P.curve().a4()
    B=P.curve().a6()
    h=normalizer(P,A,B,M)
    if T is None:
        u=[0]*len(a)
        D=divs(P[0],P[1],A,B)
        def W(i,j):
            assert j==0
            return D(i) if i>=0 else -D(-i)
    else:
        assert all(b!=0 for b in u) and sum(b*c for b,c in zip(a,u))==0
        W=rank_two(P[0],P[1],T[0],T[1],A,B)
    cache={}
    for i,j in zip(a,u):
        for k in range(M):
            m=i*k
            w=W(m,j)
            x=P[0]*w*w-W(m+1,j)*W(m-1,j)
            cache[k,i,j]=[W(2*m,2*j)]+[(x-e*w*w)**2-(3*e*e+A)*w**4 for e in roots]
    weights=[h**(-4*k*k) for k in range(M)]
    def val(U):
        return sum(weights[k]*prod(cache[k,i,j][t] for i,j,t in zip(a,u,U)) for k in range(M))
    return val


def run(row,D):
    E,P,roots=setup(row)
    A,B=E.a4(),E.a6()
    K=P.base_ring()
    r=row[-1]
    M=r*D
    a=norm_vector(M)
    h=normalizer(P,A,B,M)
    o=coordinates(P,roots,M,a)
    labels=list(product(range(4),repeat=len(a)))
    origin=[o(v) for v in labels]
    b=next(i for i,t in enumerate(origin) if t)
    H=[j*P for j in range(r)]
    tests=H[2:-1]+[E(e,0) for e in roots]
    tests.append(P+E(roots[0],0))
    for j in range(10):
        x=K.gen()+j
        if E.is_x_coord(x):
            V=E.lift_x(x)
            if V not in H:tests.extend([V,V+P])
            break
    accepted=rejected=0
    for T in tests:
        R=T+P if T[1]==0 else T
        assert R!=P and R!=-P and R[1]!=0
        v=table(A,B,P,R[0],R[1],M,a,roots,h)
        row2=[v(w) for w in labels]
        assert any(row2)
        flag=all(origin[b]*x==row2[b]*y for x,y in zip(row2,origin))
        assert flag==(T in H)
        accepted+=int(flag)
        rejected+=int(not flag)
    print("p",row[0],"r",r,"M",M,"a",a,"rows",len(labels),"accept",accepted,
          "reject",rejected,flush=True)
    return accepted,rejected,len(tests)*len(labels)


def exceptional(row):
    E,P,roots=setup(row)
    K=P.base_ring()
    M=901
    a,u=(1,30),(30,-1)
    # u(P) is the same as i(30P). Try a point off H.
    assert 30*30*P==-P
    T=next(E.lift_x(K.gen()+j) for j in range(20) if E.is_x_coord(K.gen()+j))
    assert T not in [j*P for j in range(53)]
    a1=coordinates(P,roots,M,a,T,u)
    nz=sum(bool(a1((0,j))) for j in range(4))
    assert nz
    print("off subgroup",row[0],"r 53 M 901 nonzero",nz,flush=True)


if __name__=='__main__':
    set_random_seed(4188)
    cases=[(113,3,6,39,2,5),(19,0,5,1,5,9),(31,1,18,10,6,15),
           (5,2,1,0,1,7),(41,0,1,1,17,21),(101,1,2,4,26,25)]
    checks=[run(row,d) for row in cases for d in (1,3)]
    print("total",tuple(map(sum,zip(*checks))))
    for row in [(47,5,8,0,14,53),(59,1,46,0,20,53)]:exceptional(row)
    print("PASS")
