"""Fixed tests of the small symmetric matrix and the formal diagonal.

All submatrices and, on the smallest boxes only, the full power series
tables are expanded. No input is read. Run with SageMath.
"""
from collections import Counter
from itertools import combinations,product
from sage.all import EllipticCurve, GF, diagonal_matrix, identity_matrix, matrix, prod, set_random_seed


def sample_rows(E,W,points,d):
    a1,a2,a3,a4,_ = E.a_invariants()
    k=E.base_field()
    bound=d-int(bool(W))
    def row(T):
        x,y=T.xy()
        if W==T:
            return [k.zero()]*(d-1)+[2*y+a1*x+a3]
        vals=[x**i for i in range(bound//2+1)]
        vals.extend(x**i*y for i in range((bound-1)//2))
        if W:
            if T==-W:
                h=(3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
            else:
                h=(y-(-W)[1])/(x-W[0])
            vals.append(h)
        assert len(vals)==d
        return vals
    return matrix(k,[row(T) for T in points])


def symmetrize(K,D):
    k=K.base_ring()
    d=K.ncols()
    C=D*K-K*D
    assert C.rank() in (0,2)
    if C.is_zero():
        assert K.is_diagonal()
        return K
    a,b=C.pivots()
    cols=C.matrix_from_columns([a,b])
    other=cols.solve_right(C).transpose()
    assert cols*other.transpose()==C
    factors=[]
    for i in range(d):
        x,y=cols[i]
        u,v=other[i]
        t=u/y if y else (-v/x if x else k(1))
        assert t and (u,v)==(t*y,-t*x)
        factors.append(t)
    S=diagonal_matrix(factors)*K
    assert S==S.transpose() and (D*S-S*D).rank()==2
    return S


def diagonal_check(S,D,zeros,st):
    d=S.ncols()
    k=S.base_ring()
    q=int(k.cardinality())
    ii=identity_matrix(k,d)
    al=[k.zero() for _ in range(d)]
    for i in range(d):
        for t in k:
            if not t: continue
            al[i]=t
            if (ii+diagonal_matrix(al)*S).det(): break
            st['retry']+=1
        assert al[i] and (ii+diagonal_matrix(al)*S).det()
    A=diagonal_matrix(al)*S
    U=A*(ii+A).inverse()
    assert (D*U-U*D).rank()<=2
    assert (diagonal_matrix(al).inverse()*U).is_symmetric()
    # Build det(I-XU) by the permutation formula, independently of
    # the principal minors of S. The diagonal is extracted by convolution.
    from sage.all import PolynomialRing
    R=PolynomialRing(k,d,'X')
    den=(ii.change_ring(R)-diagonal_matrix(R.gens())*U.change_ring(R)).det()
    coef=[(tuple(key),c) for key,c in den.dict().items() if sum(key)]
    assert den.constant_coefficient()==1
    table={}
    for e in product(range(q),repeat=d):
        val=k(int(not any(e)))
        for r,c in coef:
            if all(i>=j for i,j in zip(e,r)):
                val-=c*table[tuple(i-j for i,j in zip(e,r))]
        table[e]=val
    st['slots']+=len(table)
    one=k.one()
    lam=[[one]*d]+[[k(j!=i) for j in range(d)] for i in range(d)]+[
        [k.gen()**(1+i) for i in range(d)]]
    for w in lam:
        diag=sum(c*prod([one+w[i] for i in range(d) if e[i]==q-1],one)
                 for e,c in table.items())
        got=prod([one+t for t in w],one)-diag
        desired=sum(prod([w[i] for i in inds],one) for inds in zeros)
        assert got==desired
        st['diagonals']+=1
    st['dense']+=1


def check(E,P,r,T,d,st,dense):
    k=E.base_field()
    # A nonminimal annihilator is used even when the group is noncyclic.
    M=int(E.cardinality())
    while M%2==0: M//=2
    M*=3
    points=[(2**i)*(((M+1)//2)*P) for i in range(d)]
    if len(set(z[0] for z in points))!=d:
        if r>2**(d-1):
            assert r==2**(d-1)+1
            st['collision']+=1
        return
    assert T and not M*T
    W=T-sum(points,E(0))
    A=sample_rows(E,W,points,d)
    B=sample_rows(E,W,[-z for z in points],d)
    assert B.is_invertible()
    D=diagonal_matrix([z[0] for z in points])
    S=symmetrize(A*B.inverse(),D)
    st['matrices']+=1
    st['W0']+=int(not W)
    st['Wsupport']+=int(W in points or -W in points)
    st['pdiv']+=int(r%k.characteristic()==0)
    orbit=[i*P for i in range(r)]
    st['outside']+=int(T not in orbit)
    zeros=[]
    weight=lambda I:sum(2**i for i in I)
    for h in range(1,d+1):
        inds=list(combinations(range(d),h))
        for I,J in product(inds,repeat=2):
            sub=S.matrix_from_rows_and_columns(list(I),list(J))
            expect=orbit[(weight(I)+weight(J))%r]==2*T
            assert sub.rank()==h-int(expect)
            st['minors']+=1
            if I==J:
                st['principal']+=1
                assert expect==(orbit[weight(I)%r]==T)
                if expect: zeros.append(I)
    st['multiple']+=int(len(zeros)>1)
    if dense: diagonal_check(S,D,zeros,st)


def main():
    set_random_seed(41876)
    st=Counter()
    for q in (4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,37,43,49):
        k=GF(q,name='a')
        a=k.gen() if k.degree()>1 else k(2)
        used=set()
        for eq in ([0,0,1,0,0],[1,a,0,0,1],[a,1,1,1,a],[1,1,a,a,1],
                   [0,0,0,1,1],[0,0,0,a,1],[0,0,0,-1,0]):
            try:
                E=EllipticCurve(k,eq)
            except ArithmeticError:
                continue
            odds=[T for T in E.points() if T and T.order()%2]
            for P in odds:
                r=int(P.order())
                if r in used or r<3: continue
                used.add(r)
                outside=[T for T in odds if T not in [i*P for i in range(r)]]
                starts=[P,-P]+outside[:1]
                for d in range(2,min(5,(r-1).bit_length())+1):
                    center=((2**d-1)*((r+1)//2))*P
                    tests=starts+[center,center+P,center-P]
                    if d>=4: tests=tests[:2]
                    for j,T in enumerate(tests):
                        if not T: continue
                        dense=(q**d<=2200 and j==0)
                        check(E,P,r,T,d,st,dense)
    for key in ['matrices','outside','Wsupport','W0','collision','dense','diagonals','pdiv','multiple','retry']:
        assert st[key]>0,key
    print('Matrices={matrices} W=O:{W0} W in samples:{Wsupport} p divides r:{pdiv} outside:{outside} multiple hits:{multiple}.'.format(**st))
    print('Nonempty square minors={minors}, including principal={principal}. Order boundary collisions={collision}.'.format(**st))
    print('Dense formal tables={dense}, slots={slots}, weighted diagonal evaluations={diagonals}, rejected scale choices={retry}.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
