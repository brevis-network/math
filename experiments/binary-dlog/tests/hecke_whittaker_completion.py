"""Extra rational-place Hecke checks for hecke_whittaker_odd.py.

A non-split semistable even bundle descends from L_U and L_{tau U}.
Its rational Hecke modifications are all stable. The q+1 direction
parameters at a rational place act by multiplication on a norm-one circle.
This file checks their flag coordinates against the marked lines and
adds all corresponding equations, including the reverse modification.
"""
from collections import defaultdict


def projectivity(src, dst, K):
    """Map the first three source marks to their targets and check all."""
    def v(x):
        return (K.one(),K.zero()) if x is None else (x,K.one())
    def det(a,b):
        return a[0]*b[1] + a[1]*b[0]
    def ratio(x,y):
        assert x or y
        return x/y if y else None
    p0,p1,p2 = [v(x) for x in src[:3]]
    t0,t1,t2 = [v(x) for x in dst[:3]]
    c = det(t2,t1)*det(p0,p2)
    d = det(t0,t2)*det(p2,p1)
    def transform(x):
        r=v(x)
        a,b = c*det(r,p1),d*det(p0,r)
        return ratio(a*t0[0]+b*t1[0],a*t0[1]+b*t1[1])
    assert all(transform(x)==y for x,y in zip(src,dst))
    return transform


def chord_ratio(A,B,C,D,K):
    """Function of divisor [A]+[B]-[C]-[D] for nonzero points."""
    assert A+B==C+D and all(P!=0 for P in (A,B,C,D))
    assert A!=C and A!=D
    zero,one=K.zero(),K.one()
    if A+B==0:
        def vertical(P):
            if P==0:
                return one
            if P[0]==C[0]:
                return None
            return (P[0]+A[0])/(P[0]+C[0])
        return vertical
    def slope(P,Q):
        if P==Q:
            return P[0]+P[1]/P[0]
        return (P[1]+Q[1])/(P[0]+Q[0])
    m,n=slope(A,B),slope(C,D)
    assert m!=n
    def rat(P):
        if P==0:
            return one
        x,y=P.xy()
        s=y+A[1]+m*(x+A[0])
        t=y+C[1]+n*(x+C[0])
        if not s and not t:
            # Common third point, including a tangent on either side.
            if not x:
                return one
            z=x+y/x
            s,t=z+m,z+n
        assert s or t
        return s/t if t else None
    return rat


def extra_rows(q,N,cfg,u,charts,di,var,width):
    K,k,E,Q,X,XQ,T,H=cfg
    P1=list(K)+[None]
    U1=[t for t in K if t**(q+1)==1]
    assert len(U1)==q+1
    M=len(T)
    def conj(z):
        return None if z is None else z**q
    def frob(P):
        return X(0) if P==0 else X(P[0]**q,P[1]**q)
    # Atkin-Lehner both ways. The coordinate in the forward plane is
    # the conjugate of the affine parameter of the reverse extension.
    for a in range(M):
        marks=charts[a][1]
        src=[conj(marks[T.index(T[a]-P)]) for P in T]
        swap=projectivity(src,marks,K)
        for z in P1:
            y=swap(conj(z))
            assert swap(conj(y))==z
            if var[a,z] != var[a,y]:
                row=[0]*width
                row[var[a,z]]=1
                row[var[a,y]]=-1
                yield "W",row
    pts=X.points()
    reps={}
    for U in pts:
        if U in T or U in (XQ,-XQ):
            continue
        j=H.index(U-frob(U))
        if 1<=j<=N//2:
            reps.setdefault(j,U)
    assert len(reps)==N//2
    for j,U in sorted(reps.items()):
        V=frob(U)
        d=T.index(U+V)
        b0=next(b for b in T if U-b not in (XQ,-XQ))
        funcs=[(lambda P:K.one()) if B==b0 else
               chord_ratio(V-B,U-b0,U-B,V-b0,K) for B in T]
        # JH of the other even endpoint is the degree-two fibre w=Norm(mu).
        w0=chord_ratio(V-XQ,U+XQ,V+XQ,U-XQ,K)
        c=w0(b0)
        assert c and c**q==c
        def w(B):
            z=w0(B)
            return None if z is None else z/c
        for B,h in zip(T,funcs):
            r=h(XQ)
            assert w(B)==(None if r is None else r**(q+1))
        fibres=defaultdict(set)
        for B in pts:
            v=w(B)
            if v in k or v is None:
                fibres[v].add(B)
        assert len(fibres)==q+1
        def spherical(v):
            G=list(fibres[v])
            assert 1<=len(G)<=2
            if len(G)==1:
                assert G[0] in T
                return q-1 if v in (None,0) else -1
            A,B=G
            if A in T:
                assert B in T
                return 0
            assert B==frob(A)
            e=H.index(A-B)
            return -(u**e+u**(-e))
        sph=-(u**j+u**(-j))
        values={t:sph+spherical(t) for t in k+[None]}
        for x,Z in enumerate(T):
            a=T.index(T[d]-Z)
            ids=[]
            for h in funcs:
                num,den=h(XQ),h(Z)
                assert den in U1
                ids.append(None if num is None else num/den)
            trans=projectivity(ids,charts[a][1],K)
            # The q+1 neighbour labels depend only on N(mu). There are
            # q+1 orbits, with endpoints mu=0 and mu=infinity separate.
            for t in k+[None]:
                rep=None if t is None else t.sqrt()
                hu=values[t]
                row=[0]*width
                row[di[x]]=q*hu
                for kappa in U1:
                    label=trans(None if rep is None else rep*kappa)
                    row[var[a,label]]+=1
                yield "nonsplit",row
