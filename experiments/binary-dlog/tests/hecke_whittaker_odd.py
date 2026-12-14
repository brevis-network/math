"""Independent degree-1 and degree-3 Whittaker consistency test, in SageMath.

Run: sage -python tests/hecke_whittaker_odd.py

All rows used to extract the derivative are computed over the base curve
and its quadratic extension.  The final comparison uses a separate large
field and point satisfying Frobenius(P) = P+Q.  No input to the linear
system is obtained from this final comparison.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt,gcd
import sys
from time import monotonic

from sage.all import EllipticCurve, GF, PolynomialRing, matrix, prime_divisors, set_random_seed, Zmod


def norm3(v):
    x, y, z = v
    t = x or y or z
    if not t:
        raise ValueError("zero triple")
    return x/t, y/t, z/t


def cross(v, w):
    a,b,c = v
    d,e,f = w
    return norm3((b*f+c*e,c*d+a*f,a*e+b*d))


def rational_config(q, N, noncyclic=False):
    k2 = GF(q*q, "b")
    O, I = k2.zero(), k2.one()
    k = sorted((u for u in k2 if u**q == u),key=lambda u:u.to_integer())
    t = next(u for u in k2 if u**q + u == 1)
    twist = t*t+t
    assert twist in k
    M = 2*q+2-N
    for A in k:
        for B in k[1:]:
            pts = [(x,y) for x,y in product(k,k)
                   if y*y+x*y==x**3+A*x*x+B]
            if len(pts)+1 != N:
                continue
            E = EllipticCurve(k2,[1,A,0,0,B])
            X = EllipticCurve(k2,[1,A+twist,0,0,B])
            def gen(R,m):
                return m*R == 0 and all((m//p)*R != 0 for p in prime_divisors(m))
            gen_E = [E(x,y) for x,y in pts if gen(E(x,y),N)]
            pts_X = [X(x,y) for x,y in product(k,k)
                     if y*y+x*y==x**3+(A+twist)*x*x+B]
            gen_X = [Y for Y in pts_X if gen(Y,M)]
            if not gen_E or bool(gen_X) == noncyclic:
                continue
            Q = gen_E[0]
            XQ = X(Q[0], Q[1]+t*Q[0])
            T = [X(0)]+pts_X if noncyclic else [i*gen_X[0] for i in range(M)]
            assert len(T)==M
            H = [i*XQ for i in range(N)]
            assert XQ != -XQ and XQ[1]**q==(-XQ)[1]
            assert len(X.points())==M*N
            info = "noncyclic T" if noncyclic else f"generator(T)={T[1]}"
            print(f"q={q}, N={N}, #T={M}, E:A={A}, B={B}, Q={Q}, {info}")
            return k2,k,E,Q,X,XQ,T,H
    raise ValueError("no generator in the selected isogeny classes")


class Classes:
    def __init__(self):
        self.data = {}

    def leader(self,x):
        if x not in self.data:
            self.data[x] = x
        path = []
        while x != self.data[x]:
            path.append(x)
            x = self.data[x]
        for y in path:
            self.data[y] = x
        return x

    def merge(self,x,y):
        self.data[self.leader(x)] = self.leader(y)


def projective(k):
    I = k[0].parent().one()
    O = k[0].parent().zero()
    S = [(I,x,y) for x,y in product(k,k)] + [(O,I,y) for y in k]+[(O,O,I)]
    perp = {(a,b,c):[e for e in S if a*e[0]+b*e[1]+c*e[2]==0] for a,b,c in S}
    assert all(len(w)==len(k)+1 for w in perp.values())
    return S,perp


def unit_kernel(rows, width, modulus):
    """Find width-1 unit pivots, then check the full system.

    This is a certificate for the displayed examples, not a universal
    algorithm over composite rings.  A failed pivot search raises.
    """
    all_rows = [{j:int(t)%modulus for j,t in enumerate(row) if t} for row in rows]
    pivots = {}
    for row in all_rows:
        v=row.copy()
        for j in pivots:
            if v.get(j):
                c=v.pop(j)
                for i,a in pivots[j].items():
                    v[i]=(v.get(i,0)-a*c)%modulus
        j=next((i for i,a in v.items() if gcd(a,modulus)==1),None)
        if j is not None:
            c=pow(v.pop(j),-1,modulus)
            pivots[j]={i:(c*a)%modulus for i,a in v.items() if a}
            if len(pivots)==width-1:
                break
    assert len(pivots)==width-1
    u=[int(i not in pivots) for i in range(width)]
    for j in reversed(pivots):
        u[j]=(-sum(a*u[i] for i,a in pivots[j].items()))%modulus
    assert all(sum(u[j]*a for j,a in row.items())%modulus==0 for row in all_rows)
    return u


def whittaker(q,N,ell,config,composite=False,complete=False):
    """Build the linear equations for the odd infinitesimal cusp vector."""
    K,k,E,Q,X,XQ,T,H = config
    M = len(T)
    # Using point addition also covers a noncyclic X(k).
    minus = [[T.index(A-B) for B in T] for A in T]
    twice = [T.index(2*B) for B in T]
    O,I = K.zero(),K.one()
    P1 = list(K) + [None]
    R = Zmod(ell) if composite else GF(ell)
    if not composite and not R(q).is_square():
        R=GF(ell**2,"z")
    u = R(isqrt(q)) if isqrt(q)**2==q else R(q).sqrt()
    assert u**2 == q and u**N==1 and u**2 != 1
    S,perp = projective(k)
    # The section s0 corresponds exactly to the divisor [a]+D.
    xQ = XQ[0]
    s0 = norm3((xQ,I,O))
    cls = Classes()
    charts = {}
    lines = {}
    pair = {}
    for a,V in enumerate(T):
        # Embedding by 1, x, (y+y(-V))/(x+x(V)), with poles 2O+[V].
        def ev(U):
            if U == V:
                return O,O,I
            if U == 0:
                return O,I,O
            x,y = U.xy()
            if V == 0:
                return I,x,y
            if U == -V:
                # Tangent slope at -V when x(-V)=x(V), except two-torsion.
                assert x != O
                return I,x,x+y/x
            return I,x,(y+(-V)[1])/(x+V[0])

        # Parameter of the affine chart in P^1(k2) via Serre duality at D.
        # Coordinates e are linear functionals on sections of O(2O+[V]).
        d = ev(XQ)[2]
        assert d**q != d
        locations = {}
        for e in S:
            scale = e[1]+xQ*e[0]
            if scale:
                alpha = (e[2]+d**q*e[0])/((d+d**q)*scale)
                assert alpha**q+alpha == e[0]/scale
                assert (alpha*d)**q+alpha*d == e[2]/scale
                locations[e] = alpha
        assert len(locations)==q*q and len(set(locations.values()))==q*q
        pts = [ev(Y) for Y in T]
        assert pts[a] not in locations
        known = [None]+[locations[pts[minus[a][b]]] for b in range(1,M)]
        assert len(set(known))==M
        for b,alpha in enumerate(known):
            cls.merge((a,alpha),("d",minus[a][twice[b]]))
        charts[a] = locations,known,pts[a]
        lines[a] = defaultdict(list)
        for j,e in enumerate(pts):
            for s in perp[e]:
                lines[a][s].append(j)
        pair[a] = {}
        for U in X.points():
            if U in T:
                continue
            Uq = X(U[0]**q,U[1]**q)
            s = cross(ev(U),ev(Uq))
            assert s in perp
            if s in pair[a]:
                assert pair[a][s] == Uq or pair[a][s] == U
            else:
                pair[a][s] = U
        assert pair[a][s0] in (XQ,-XQ)

    # Tensor by inverses of a generating set of degree-zero line bundles.
    from hecke_whittaker_completion import projectivity
    covered = {0}
    for z in range(1,M):
        if z in covered:
            continue
        while True:
            span = covered | {minus[i][z] for i in covered}
            if span==covered:
                break
            covered=span
        for a in range(M):
            b = minus[a][twice[z]]
            U = charts[a][1]
            V = charts[b][1]
            move=projectivity(U,[V[minus[i][z]] for i in range(M)],K)
            for x in P1:
                cls.merge((a,x),(b,move(x)))

    leaders = {}
    def idx(x):
        z = cls.leader(x)
        if z not in leaders:
            leaders[z] = len(leaders)
        return leaders[z]
    di = [idx(("d",a)) for a in range(M)]
    assert len(set(di))==M
    var = {(a,x):idx((a,x)) for a in range(M) for x in P1}
    width = len(leaders)
    assert width == q*q+2
    rows = []
    cubics = {}
    counts = Counter()
    for a in range(M):
        locations,known,ea = charts[a]
        # Cusp constant term, also the sum of all directions in the chart.
        row = [0]*width
        for x in P1:
            row[var[a,x]]+=1
        rows.append(row)
        counts["cusp"]+=1
        partial = {}
        for e in S:
            if e in locations:
                partial[e]=(var[a,locations[e]],1)
            else:
                partial[e]=(di[a],1-q if e==ea else 1)

        for s in S:
            if s == s0:
                counts["D"]+=1
                continue
            roots = lines[a][s]
            if not roots:
                counts["irreducible3"]+=1
                cubics[a,s]=[partial[e] for e in perp[s]]
                continue
            # The Fourier coefficient at s is an incidence sum.
            row = [0]*width
            for e in perp[s]:
                i,r=partial[e]
                row[i]+=r
            if s in pair[a]:
                assert len(roots)==1
                U = pair[a][s]
                Uq = X(U[0]**q,U[1]**q)
                assert T[roots[0]]+U+Uq == T[a]
                j = H.index(U-Uq)
                theta = R(q)*(u**j+u**(-j))
                row[di[roots[0]]] -= theta
                counts["quadratic+rational"]+=1
            elif len(roots)==1:
                assert 3*T[roots[0]]==T[a]
                row[di[roots[0]]] -= 2*q
                counts["triple"]+=1
            elif len(roots)==2:
                r = minus[minus[a][roots[0]]][roots[1]]
                assert r in roots
                distinct = roots[1] if r==roots[0] else roots[0]
                row[di[distinct]] -= q
                counts["double+simple"]+=1
            else:
                assert len(roots)==3 and sum(T[i] for i in roots)==T[a]
                counts["three-distinct"]+=1
            rows.append(row)
    if complete:
        from hecke_whittaker_completion import extra_rows
        for label,row in extra_rows(q,N,config,u,charts,di,var,width):
            counts[label]+=1
            rows.append(row)
        print("  extra flag equations",counts["W"],"non-split equations",counts["nonsplit"])
    def full_cubics(sol):
        return {key:sum((R(coeff)*sol[i] for i,coeff in row),R.zero())
                for key,row in cubics.items()}
    if composite:
        sol=unit_kernel(rows,width,ell)
        print(f"  modulus={ell}, rows={len(rows)}, columns={width}, "
              f"certified {width-1} unit pivots and free rank-one kernel")
        delta = [R(sol[i]) for i in di]
        assert gcd(ell,*map(int,delta))==1
        print("  derivative",list(map(int,delta)))
        return delta,u,full_cubics(sol)
    mat = matrix(R, rows)
    null = mat.right_kernel().basis_matrix()
    proj = null.matrix_from_columns(di).row_space().basis_matrix()
    print(f"  ell={ell}, rows={len(rows)}, columns={width}, nullity={null.nrows()}, "
          f"projected dimension={proj.nrows()}")
    print("  counts",dict(counts))
    if proj.nrows()!=1:
        print("  projected basis",proj)
        raise AssertionError("the rational derivatives were not unique up to scale")
    print("  derivative",list(proj[0]))
    assert null.nrows()==1
    pivot=next(j for j in range(M) if proj[0,j])
    sol=null[0]*(proj[0,pivot]/null[0,di[pivot]])
    assert [sol[i] for i in di]==list(proj[0])
    return list(proj[0]),u,full_cubics(sol)


def miller(P, U, m):
    """Evaluation at P of a function with divisor m[U]-m[O]."""
    F = P.curve().base_field()
    def line(A,B):
        if A==0 or B==0:
            return F.one()
        x,y = A.xy()
        if A == -B:
            return P[0]+x
        slope = x+y/x if A==B else (B[1]+y)/(B[0]+x)
        return (P[1]+y+slope*(P[0]+x))/(P[0]+(A+B)[0])
    R = U
    f = F.one()
    for bit in bin(m)[3:]:
        f = f*f*line(R,R)
        R = R+R
        if bit=="1":
            f *= line(R,U)
            R += U
    assert R==0
    return f


def cubic_check(q,ell,config,delta,cubics,emb,P,m,g,scale,composite):
    """Check every anti-rational x-coordinate of exact degree three."""
    K,k,E,Q,X,XQ,T,H=config
    cls = GF(q**3, "c")
    a = next(t for t in k if t.minpoly().degree()==q.bit_length()-1)
    b = a.minpoly().change_ring(cls).roots(multiplicities=False)[0]
    # Embed just the common F_q, not F_{q^2}.
    inc = {sum(((a**i) for i in range(q.bit_length()-1) if mask>>i&1),K.zero()):
           sum(((b**i) for i in range(q.bit_length()-1) if mask>>i&1),cls.zero())
           for mask in range(q)}
    rev = {v:x for x,v in inc.items()}
    curve = EllipticCurve(cls,[1,inc[X.a2()],0,0,inc[X.a6()]])
    pts = [curve(0) if V==0 else curve(inc[V[0]],inc[V[1]]) for V in T]
    def frob(V):
        return curve(V[0]**q,V[1]**q)
    used=set()
    def deriv(V):
        # The cubic place of V is represented by its line in |2O+[A]|.
        Vq=frob(V)
        assert Vq!=V
        A=V+Vq+frob(Vq)
        det=pts.index(A)
        def ev(W):
            return (cls.one(),W[0], W[1] if A==0 else (W[1]+(-A)[1])/(W[0]+A[0]))
        s=tuple(rev[t] for t in cross(ev(V),ev(Vq)))
        used.add((det,s))
        return cubics[det,s]

    seen=set()
    count=0
    for U in curve.points():
        if U==0 or U[0] in rev or U[0] in seen:
            continue
        a,b,c = U[0],U[0]**q,U[0]**(q*q)
        seen.update([a,b,c])
        V=-(U+frob(U))
        assert V!=0 and V!=frob(V)
        weight=((deriv(V)+deriv(-V))/q-6*delta[0])/scale
        assert composite or weight**ell==weight
        x=P[0]
        value=x**3+emb(rev[a+b+c])*x**2+emb(rev[a*b+b*c+c*a])*x+emb(rev[a*b*c])
        assert value**m==g**int(weight)
        count+=1
    assert count==(len(curve.points())-len(pts))//6
    print(f"  verified {count} cubic products, touching {len(used)} cubic derivatives")


def field_check(q,N,ell,config,delta,u,cubics,composite=False):
    K,k,E,Q,X,XQ,T,H = config
    M = len(T)
    L = GF(q**N,"w")
    roots = K.modulus().change_ring(L).roots(multiplicities=False)
    emb = K.hom([roots[0]],L)
    A,B = emb(E.a2()),emb(E.a6())
    curve = EllipticCurve(L, [1,A,0,0,B])
    a,w = map(emb,Q.xy())
    J = curve(a,w)
    Z = PolynomialRing(L,"Z").gen()
    slope2 = (Z**(q+1)+a*(a+A)+w)/a
    slope = Z**q+Z+a+A+slope2
    P = None
    for x in (slope*slope+slope2).roots(multiplicities=False):
        if x==a:
            continue
        y = slope(x)*(x+a)+w
        if y*y+x*y != x**3+A*x*x+B:
            continue
        if curve(x**q,y**q)==curve(x,y)+J:
            P = curve(x,y)
            break
    assert P is not None
    assert all(P[0]**(q**i)!=P[0] for i in range(1,N))
    m = (q**N-1)//ell
    reps = [U for i,U in enumerate(T) if i and i<=T.index(-U)]
    assert len(reps)==M//2
    raw = [delta[T.index(-2*U)]+delta[T.index(2*U)]-2*delta[0]
           for U in reps]
    scale=delta[0].parent().one()
    if not composite and any(t**ell!=t for t in raw):
        scale = next(t for t in raw if t)
        raw = [t/scale for t in raw]
    assert composite or all(t**ell==t for t in raw)
    out = list(map(int,raw))
    vals = [(P[0]+emb(U[0]))**m for U in reps]
    from sage.all import xgcd
    g = L.one()
    b = ell
    for r,v in zip(out,vals):
        b,c,d=xgcd(b,r)
        g=g**int(c)*v**int(d)
    assert b==1
    assert g**ell==1 and g!=1
    if "--check-order" in sys.argv:
        # Only this optional verification factors the large modulus.
        assert all(g**(ell//int(p))!=1 for p in prime_divisors(ell))
        print(f"  optional factorization check: constructed base has order {ell}")
    assert all(g**r==v for r,v in zip(out,vals))
    print("  predicted log ratios on x(P)+x(U)",out)
    print(f"  verified {len(vals)} projected powers of order dividing {ell}")
    # Every rational derivative is also tested via functions on the
    # entire E(F_{q^2}), using principality of #E(F_{q^2}) times a point.
    order = M*N
    t = (Q[1]+XQ[1])/Q[0]
    assert t+t**q == 1
    seen = set()
    assert gcd(order,ell)==1
    for U in X.points():
        Uq = X(0) if U==0 else X(U[0]**q,U[1]**q)
        j = H.index(U-Uq)
        i = T.index(-Uq-U)
        seen.add(i)
        weight = (delta[i]*u**(-j)-delta[0])/scale
        assert composite or weight**ell==weight
        if U==0:
            assert weight==0
            continue
        x = emb(U[0])
        y = emb(U[1]+t*U[0])
        V = curve(x,y)
        Vq = curve(x**q,y**q)
        fm = miller(P,V,order)*miller(P,Vq,order)
        assert fm**m == g**int(2*order*weight)
    assert len(seen)==M
    print(f"  verified all {order} point weights, covering {len(seen)} rational derivatives")
    cubic_check(q,ell,config,delta,cubics,emb,P,m,g,scale,composite)


if __name__ == "__main__":
    set_random_seed(5541)
    cases = [(4,6,7),(8,12,19),(16,12,241)]
    if "--extended" in sys.argv:
        cases += [(16,14,127),(16,18,73),(16,20,61681),(16,22,89),(16,24,97)]
    if "--noncyclic" in sys.argv:
        cases = [(16,16,65537)]
    composite="--composite" in sys.argv
    if composite:
        cases=[]
        for N in [12,14,18,20,22,24]:
            q=16
            p=isqrt(q)**N-1
            bad=(q**4-1)*(q**5-1)*N*(2*q+2-N)
            while gcd(p,bad)>1:
                p//=gcd(p,bad)
            cases.append((q,N,p))
    for q,N,p in cases:
        start=monotonic()
        cfg=rational_config(q,N,"--noncyclic" in sys.argv)
        delta,u,cubics=whittaker(q,N,p,cfg,composite,"--complete" in sys.argv)
        field_check(q,N,p,cfg,delta,u,cubics,composite)
        print("  seconds",round(monotonic()-start,2),flush=True)
