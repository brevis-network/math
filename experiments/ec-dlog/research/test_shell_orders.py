"""Finite order sets for Gaussian projections and for the two-layer example."""
from itertools import combinations_with_replacement
from sage.all import matrix, prod, set_random_seed
from test_shell_cutoff import rows,K
from test_shell_geometry import degree


def orders(A,h,M,two=False):
    B=A*A+1
    V=list(dict.fromkeys(rows(A,M,two)))
    mat=matrix(K,[list(f.padded_list(M+1))+[1] for f in
                  ((prod(z)).truncate(M+1) for z in combinations_with_replacement(V,h))])
    piv=mat.pivots()
    assert M+1 not in piv
    spec=mat.matrix_from_columns(piv).solve_right(mat.column(M+1))
    cut=max(t for t,x in zip(piv,spec) if x)
    # These pivots occur already in the data truncated to M.  For the
    # basic one-layer systems we also computed to the geometric bound.
    R=max(piv)
    s=set(piv)
    full=next(j for j in range(M+2) if j not in s)
    W={i+j for i in s for j in s if i!=cut}
    gap=next(j for j in range(2*cut,2*R+2) if j not in W)
    if gap>2*cut and h>=2:
        assert R!=cut and gap>R
        last=W
        for t in range(1,6):
            last={a+b for a in last for b in s}
            assert all(j in last for j in range(gap+t*R))
    if not two:
        D=degree(B)
        assert R<=h*D and M>=h*D
        assert h*D+1-len(piv)<=(D-1)*(D-2)//2 or h<D-1
    print("B",B,"layers",1+int(two),"h",h,"rank, cutoff, first gap, last, doubled bound",
          (len(piv),cut,full,R,gap),flush=True)
    return s,cut


def run():
    set_random_seed(17303)
    for A in [2,4,6,8,10,12,14]:
        B=A*A+1
        D=degree(B)
        hmax=6 if A<=4 else 3 if A<=8 else 2
        record=[({0},0)]
        for h in range(1,hmax+1):
            s,c=orders(A,h,D*h)
            for t in range(1,h):
                Si,ci=record[t]
                Sj,cj=record[h-t]
                assert c>=ci+cj
                assert all(x+y in s for x in Si for y in Sj)
                assert all(x+y!=c or (x==ci and y==cj) for x in Si for y in Sj)
                assert len([i for i in Si if i<=c])+len([i for i in Sj if i<=c])<=c+2
            record.append((s,c))
    for h,M in [(1,36),(2,180),(3,500)]:
        orders(2,h,M,True)
    print('PASS')


if __name__=='__main__':run()
