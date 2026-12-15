"""Ratios of neighboring elliptic minors on bounded Cartesian grids."""
from collections import Counter
from itertools import product, combinations
from math import comb
from sage.all import EllipticCurve, GF, matrix, set_random_seed
from test_minor_ratios import row


def run(E,P,d,st):
    k = E.base_field()
    O = E(0)
    p,q = int(k.characteristic()),int(k.cardinality())
    pairs = [[a*(3**i)*P for a in (1,2)] for i in range(d)]
    a = (d-1)//2
    mark = pairs[0]
    X = list(product(*pairs[1:1+a]))
    Y = list(product(*pairs[1+a:]))
    A = [sum(G,O) for G in X]
    B = [sum(G,O) for G in Y]
    assert len(set(B))==len(B)
    assert len({S+T for S in A for T in mark}) == 2*len(A)
    for T in [O, P,-P]+[i*P for i in range(10,220,4)]:
        cols = {R:row(E,T,R,d) for pair in pairs for R in pair}
        mats = [matrix(k,[[matrix(k,[cols[Z] for Z in (e,)+L+R]).det()
                           for R in Y] for L in X]) for e in mark]
        assert all(M.rank()<=comb(d-1,a) for M in mats)
        allowed = [j for j in range(len(Y)) if all(mats[e][i,j]
                   for i,e in product(range(len(X)),range(2)))]
        assert len(Y)-len(allowed)<=1
        st['deleted'] += len(Y)-len(allowed)
        M0,M1 = [M.matrix_from_columns(allowed) for M in mats]
        inverse = M0.apply_map(lambda z:1/z)
        M = M1.elementwise_product(inverse)
        h = min(M.nrows(),M.ncols()-1)
        assert M[:h,:].rank()==h
        assert M[:h,:].rank()<=M1.rank()*inverse.rank()
        for exp in (1,2,p,p*p):
            remaining = exp
            while remaining%p==0: remaining //= p
            rows = min(M.nrows(),(M.ncols()-1)//remaining)
            assert M[:rows,:].apply_map(lambda v:v**exp).rank()==rows
            st['powers'] += 1
        J = M0.apply_map(lambda v:v**(q-1))
        dual = matrix(k,[[k(q-1)*M0[i,j]**(q-2)*M1[i,j]
                         for j in range(M.ncols())] for i in range(M.nrows())])
        assert J.rank()==1 and dual==-M
        st['dual'] += 1
        st['max_rank'] = max(st['max_rank'],M.rank())
        for n in range(2,min(M.nrows(),M.ncols())+1):
            for I in combinations(range(M.nrows()),n):
                for J in combinations(range(M.ncols()),n):
                    sub = M.matrix_from_rows_and_columns(I,J)
                    target = n*T-mark[1]-(n-1)*mark[0]-sum((A[i] for i in I),O)
                    eq = sum((B[allowed[j]] for j in J),O)==target
                    assert sub.rank()==n-int(eq)
                    st['square'] += 1
                    st['singular'] += eq


def main():
    set_random_seed(78456)
    st = Counter()
    for q in [173,193,491,509,729,1024]:
        k=GF(q,name='a')
        a=k.gen()
        u={509:k(2),729:a+1,1024:a}.get(q,k.one())
        E=EllipticCurve(k,[1,0,0,u,1])
        d=4 if q<300 else 5
        P=next(R for R in E.points() if R.order()>2*3**d)
        run(E,P,d,st)
    assert min(st['deleted'],st['singular'])>0
    print('Ratio matrices={dual}, power tests={powers}, deleted columns={deleted}, maximum rank={max_rank}.'.format(**st))
    print('Square ratio submatrices={square}, singular with defect one={singular}.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
