"""Fixed algebraic checks for the short map and plane principal-divisor tests.

There are no arguments.  The singular plane model is the quintic with
affine coordinates X=x and W=xy on small explicit elliptic curves.  The
known normalization lets us compare with the genus-one group law.
"""
from sage.all import GF, EllipticCurve, PolynomialRing, matrix, set_random_seed
from itertools import combinations
set_random_seed(39142)


def plane_check(q, coeff):
    K = GF(q, name='t')
    E = EllipticCurve(K,coeff)
    a1,a2,a3,a4,a6 = E.a_invariants()
    R = PolynomialRing(K,'x')
    x = R.gen()
    cubic = x**3+a2*x**2+a4*x+a6
    linear = a1*x+a3

    # On the normalization, represent a polynomial by A(x)+B(x)*y.
    # A line has divisor class 5[O]. In degree j use X^i W^b, i < 5.
    one = R.one(), R.zero()
    powers = [one]
    def monomial(i,j):
        while len(powers)<=j:
            a,b = powers[-1]
            powers.append((x*b*cubic,x*(a-b*linear)))
        a,b = powers[j]
        return a.shift(i),b.shift(i)
    def basis(n):
        return [(i,j) for i in range(min(n+1,5)) for j in range(n+1-i)]
    def order(f):
        return max(2*f[0].degree(), 3+2*f[1].degree() if f[1] else -1)
    def vec(f):
        a,b = f
        rows = {2*i:v for i,v in a.dict().items()}
        rows.update({3+2*i:v for i,v in b.dict().items()})
        return rows

    # G=X^6 kills the normalization quotient (total length 5).
    # At the point at infinity X vanishes to order 3, so 18 is the
    # actual maximum vanishing order of G, below the degree bound 30.
    p = int(K.characteristic())
    P = p
    while P<=18:
        P*=p
    m,e = 2,6
    cand = basis(m+e)
    pivot = {2*i+5*j+12*(P-1):(i+6*(P-1),j) for i,j in basis(P*m+e)}
    assert len(pivot)==len(basis(P*m+e))
    def rem(i,j):
        f = monomial(P*i,P*j)
        rest = {}
        while f[0] or f[1]:
            v = order(f)
            a,b = f
            if v in pivot:
                h,k = monomial(*pivot[v])
                assert order((h,k))==v
                c = b.leading_coefficient() if v%2 else a.leading_coefficient()
                f = a-c*h,b-c*k
            else:
                if v%2:
                    rest[v]=b.leading_coefficient()
                    f = a,b-b.leading_coefficient()*x**b.degree()
                else:
                    rest[v]=a.leading_coefficient()
                    f = a-a.leading_coefficient()*x**a.degree(),b
            assert (not f[0] and not f[1]) or order(f)<v
        return rest

    # Linearize the Frobenius equations by the inverse scalar Frobenius.
    rows = [rem(i,j) for i,j in cand]
    pos = sorted(set().union(*(v.keys() for v in rows)))
    inv = pow(int(P),-1,q-1)
    for u in K:
        assert (u**P)**inv==u
    M = matrix(K,[[row.get(j,K.zero())**inv for j in pos] for row in rows])
    ker = M.left_kernel().basis_matrix()
    # dim H^0(10[O])=10 by Riemann-Roch. Compare the whole space.
    assert ker.nrows()==10
    normalized = []
    for row in ker.rows():
        a,b = one[1],one[1]
        for c,(i,j) in zip(row,cand):
            h,k = monomial(i,j)
            a,b = a+c*h,b+c*k
        assert a%x**6==b%x**6==0
        f = a//x**6,b//x**6
        assert order(f)<=10
        normalized.append(f)
    assert matrix(K,[[vec(f).get(j,0) for j in range(11)] for f in normalized]).rank()==10

    # A=[P1]+[P2]-[R1]-[R2]. B=(x-x(R1))(x-x(R2)) gives
    # Z+A=[P1]+[P2]+[-R1]+[-R2]+6[O]. At O use the known normalization.
    good = [T for T in E.points() if T and T[0] and 2*T]
    def test_case(T1,T2,R1,R2):
        points = [T1,T2,-R1,-R2]
        def constraints(f):
            a,b = f
            return [a(T[0])+b(T[0])*T[1] for T in points]+[vec(f).get(j,0) for j in range(5,11)]
        space = matrix(K,[constraints(f) for f in normalized]).left_kernel().dimension()
        assert space==int(T1+T2==R1+R2)
        return space
    # Without the Frobenius condition more than four unknowns survive
    # even after the test at infinity. Four finite zeros never suffice.
    assert sum(2*i+5*j<=16 for i,j in cand)>4
    cnt = [0,0]
    for R1,R2 in combinations(good,2):
        if min(cnt)>=12:
            break
        if not R1+R2:
            continue
        for T1 in good:
            T2=R1+R2-T1
            if not T2 or not T2[0] or not 2*T2:
                continue
            if len({T[0] for T in (T1,T2,R1,R2)})!=4:
                continue
            cnt[test_case(T1,T2,R1,R2)]+=1
            T3=next(T for T in good if T[0] not in {T1[0],T2[0],R1[0],R2[0]})
            cnt[test_case(T1,T3,R1,R2)]+=1
            if min(cnt)>=12:
                break
    assert min(cnt)>=12
    print(f'Quintic q={q:3d} P*={P:3d} sections={len(cand)}->{ker.nrows()} principal={cnt[1]} nonprincipal={cnt[0]}',flush=True)



def point_table_check():
    # An elliptic quotient by translations of order two. All labels in A
    # are computed in the domain group before constructing the test map.
    K = GF(103)
    Y = EllipticCurve(K,[2,1])
    assert Y.cardinality()==106
    T = next(T for T in Y.points() if T and not 2*T)
    S = [z for z in Y.points() if z and z!=T]
    z0 = S[0]
    def label(z):
        return (z-z0)+((z+T)-(z0+T))
    A = set(map(label,S))
    assert len(A)==52
    I = next(z for z in S if label(z))
    gen = label(I)
    # Exhaustive listing of the small set of point labels.
    positions={j*gen: j for j in range(53)}
    assert len(positions)==53 and A < set(positions)
    phi = Y.isogeny(T, algorithm='velu')
    C = phi.codomain()
    images = [R for R in C.points() if not 53*R]
    assert len(images)==53
    # Interpolate using functions with pole order at most 27 at O.
    F = PolynomialRing(K,'X')
    x = F.gen()
    cubic = x**3+2*x+1
    def mul(f,g):
        a,b=f
        c,d=g
        return a*c+cubic*b*d,a*d+b*c
    def run(v):
        labels=[j*v for j in range(53)]
        table=[(z,labels[positions[label(z)]]) for z in S if label(z)]
        B=matrix(K,[[z[0]**j for j in range(14)]+[z[1]*z[0]**j for j in range(13)] for z,_ in table])
        def split(row):
            return F(list(row[:14])),F(list(row[14:27]))
        results=[]
        for k in (0,1):
            M=B.augment(matrix(K,[list(-val[k]*B[j]) for j,(_,val) in enumerate(table)]))
            ker = M.right_kernel()
            if ker.dimension()==0:
                return False
            row = ker.basis()[0]
            results.append((split(row[:27]),split(row[27:])))
        (a,b),(c,d)=results
        assert any(b) and any(d)
        if matrix(K,[list(a[0][i] for i in range(14))+list(a[1][i] for i in range(13)),
                     list(b[0][i] for i in range(14))+list(b[1][i] for i in range(13))]).rank()<2:
            return False
        assert C.a1()==C.a2()==C.a3()==0
        u=mul(mul(a,a),a)
        w=mul(mul(a,b),b)
        t=mul(mul(b,b),b)
        rhs=tuple(u[i]+C.a4()*w[i]+C.a6()*t[i] for i in range(2))
        return mul(mul(c,c),t)==mul(mul(d,d),rhs)
    passed = [v for v in images if v and run(v)]
    # On rational points the quotient image has order 53, so the half
    # of phi(gen) induces the degree-two quotient itself after translation.
    assert set(passed)=={j*phi(gen) for j in [1,26,27,52]}
    assert all(27*phi(label(z))==phi(z)-phi(z0) for z in S)
    assert all(2*(phi(z)-phi(z0))==phi(label(z)) for z in S)
    print(f'Quotient q=103 points={len(S)} distinct={len(A)} generated={len(positions)} homomorphisms={len(images)} maps={len(passed)} (degrees 2 and 8, both signs)',flush=True)


def main():
    for q,coeff in [(64,[1,0,0,0,1]),(81,[0,1,0,0,1]),(125,[0,0,0,2,1]),(49,[0,0,0,1,1])]:
        plane_check(q,coeff)
    point_table_check()
    print('PASS')


if __name__=='__main__':
    main()
