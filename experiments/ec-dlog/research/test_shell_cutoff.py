"""Exact least common shell prefixes, with dual certificates over a fixed prime field."""
from itertools import combinations_with_replacement
from math import isqrt
import json
from pathlib import Path
from sage.all import GF, PolynomialRing, matrix, vector, prod, set_random_seed

p=6569
K=GF(p)
R=PolynomialRing(K,'T')


def rows(A,m,two):
    B=A*A+1
    D=B**2 if two else B
    points=[{} for _ in range(D)]
    for x in range(-isqrt(m),isqrt(m)+1):
        bound=isqrt(m-x*x)
        for y in range(-bound,bound+1):
            k=x*x+y*y
            z=(x+A*y)%D
            points[z][k]=points[z].get(k,0)+1
    vals=[R(a) for a in points]
    if not two:return vals
    upper=[sum(vals[j::B]) for j in range(B)]
    return [sum((vals[(z-B*j)%D]*upper[j] for j in range(B)),R.zero()).truncate(m+1)
            for z in range(D)]


def cert(A,m,h,two=False):
    tab=rows(A,m,two)
    rep=list(dict.fromkeys(tab))
    positions=[tab.index(r) for r in rep]
    labels=list(combinations_with_replacement(positions,h))
    P=matrix(K,[prod(tab[j] for j in lab).truncate(m+1).padded_list(m+1) for lab in labels])
    one=vector(K,[1]*len(labels))
    piv=P.pivots()
    x=P.matrix_from_columns(piv).solve_right(one)
    stop=max(i for i,a in zip(piv,x) if a)
    c=vector(K,stop+1)
    for i,a in zip(piv,x):
        if i<=stop:c[i]=a
    Y=P[:,:stop+1]
    assert Y*c==one
    # In the dual system the constant column is the last column.
    U=Y[:,:stop].augment(one)
    rhs=vector(K,[0]*stop+[1])
    inds=U.transpose().pivots()
    M=U.matrix_from_rows(inds)
    b=M.transpose().solve_right(rhs)
    assert M.transpose()*b==rhs
    assert sum(b)==1 and b*Y.matrix_from_rows(inds).column(stop)==1/c[-1]
    data={'A':A,'height':h,'prime':p,'two_layers':two,'first_solvable_degree':int(stop),
          'representatives':positions,'primal':[int(w) for w in c],
          'dual':[[list(labels[i]),int(w)] for i,w in zip(inds,b) if w]}
    print('A=%2d layers=%d modulus=%3d height=%d tuples=%3d cutoff=%3d dual_support=%3d'%
          (A,1+int(two),len(tab),h,len(labels),stop,len(data['dual'])),flush=True)
    return data


def check_external(dic):
    # Reconstruct each scalar theta series independently via the second
    # lattice coordinate, then verify the two linear systems.
    A=dic['A']
    assert dic['prime']==p
    B=A*A+1
    D=B**2 if dic['two_layers'] else B
    m=dic['first_solvable_degree']
    h=dic['height']
    T=R.gen()
    def along(z):
        acc=R.zero()
        for y in range(-isqrt(m),isqrt(m)+1):
            r=isqrt(m-y*y)
            j=(z-A*y+r)%D-r
            for x in range(j,r+1,D):acc+=T**(x*x+y*y)
        return acc
    U=[along(z) for z in range(D)]
    if D>B:
        V=[R.zero() for z in range(D)]
        for i,a in enumerate(U):
            for j,b in enumerate(U):
                V[(i+B*j)%D]+=(a*b).truncate(m+1)
        U=V
    X=list(dict.fromkeys(U))
    assert set(X)=={U[i] for i in dic['representatives']}
    c=vector(K,dic['primal'])
    assert len(c)==m+1
    for sel in combinations_with_replacement(X,h):
        assert vector(K,prod(sel).truncate(m+1).padded_list(m+1))*c==1
    assert all(len(l)==h and min(l)>=0 and max(l)<D for l,w in dic['dual'])
    assert sum(w for l,w in dic['dual'])%p==1
    W=sum(K(w)*prod(U[i] for i in l) for l,w in dic['dual'])
    assert W.valuation()==m and W[m]*c[-1]==1


if __name__=='__main__':
    set_random_seed(17303)
    examples=[cert(A,m,h) for A,m in [(2,4),(4,40),(6,175),(8,490)] for h in (1,2,3)]
    examples.extend(cert(2,380,h,True) for h in (1,2,3))
    path=Path(__file__).with_name('shell-cutoff-certificate.json')
    if '--generate' in __import__('sys').argv:
        path.write_text(json.dumps(examples,sort_keys=True,separators=(',',':'))+'\n')
    saved=json.loads(path.read_text())
    assert len(saved)==len(examples)
    for x,y in zip(saved,examples):
        assert all(x[k]==y[k] for k in x if k not in ('primal','dual'))
        check_external(x)
    print('Both directions verified over F_%d for %d systems.'%(p,len(saved)))
    print('PASS')
