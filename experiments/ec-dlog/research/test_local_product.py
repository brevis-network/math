"""Fixed finite-field identities for local-product.md; no input arguments."""
from collections import Counter
from itertools import product
from sage.all import GF, EllipticCurve, PolynomialRing, matrix, set_random_seed, prod


def prepare(E, M, d):
    k = E.base_field()
    L = 3*d+1
    p = int(k.characteristic())
    R = PolynomialRing(k,'u')
    u = R.gen()
    def trim(f): return f.truncate(L)
    def inv(f): return f.inverse_mod(u**L)
    def power(f,j):
        return power_mod_local(f,j,u**L)
    # v=-1/y=u^3*w, so x=u^(-2)*a and y=-u^(-3)*a, with a=1/w.
    a1,a2,a3,a4,a6=E.a_invariants()
    w=R.one()
    for _ in range(L):
        w=trim(1+(a1*u+a2*u**2)*w+(a3*u**3+a4*u**4)*w**2+a6*u**6*w**3)
    a=inv(w)
    def chord(T,S):
        if not S or not T:
            return R.one()
        x,y=T.xy()
        if T==-S:
            return trim(a-x*u**2)
        if T==S:
            slope=(3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
        else:
            slope=(S[1]-y)/(S[0]-x)
        return trim((a*(1+slope*u)+(y-slope*x)*u**3)*inv(a-(T+S)[0]*u**2))
    PP=p
    while PP<L: PP*=p
    m_inv=pow(M,-1,PP)
    def h(T):
        if not T:
            return u
        S=T
        f=R.one()
        for digit in bin(M)[3:]:
            f=trim(f*f*chord(S,S))
            S+=S
            if digit=='1':
                f=trim(f*chord(S,T))
                S+=T
        assert not S and f[0]==1
        g=power(f,m_inv)
        assert g[0]==1 and power(g,M)==f
        return g

    basis=[trim(u**(d-2*i)*a**i) for i in range(d//2+1)]
    basis.extend(trim(-u**(d-2*j-3)*a**(j+1)) for j in range((d-1)//2))
    coords=lambda g:[g[i] for i in range(L)]
    rows=matrix(k,[coords(v) for v in basis])
    assert rows.rank()==d
    proj=rows.right_kernel().basis_matrix()
    assert proj.nrows()==L-d and (proj*rows.transpose()).is_zero()
    return h,proj,L,coords


def power_mod_local(a,j,mod):
    v=mod.parent().one()
    while j:
        if j%2: v=v*a%mod
        a=a*a%mod
        j//=2
    return v


def example(E,M,points,d,st,interpolate=False):
    k=E.base_field()
    p=int(k.characteristic())
    h,A,L,coords=prepare(E,M,d)
    values={T:h(T) for T in points}
    one=values[points[0]].parent().one()
    zero=E(0)
    cases=[]
    for i in range(len(points)):
        base=[points[(i+3*j+j*j)%len(points)] for j in range(d-1)]
        cases.append(base+[-sum(base,zero)])
        cases.append(base+[points[i]])
        cases.append([points[i]]*d)
    cases.append([zero]*d)
    nonzero=next(T for T in points if T)
    if p<=d:
        cases.append([nonzero]*p+[zero]*(d-p))
        st['p_repeat']+=1
    def result(case):
        for T in case:
            if T not in values: values[T]=h(T)
        row=coords(prod([values[T] for T in case],one))
        v=A*matrix(k,L,1,row)
        ok=(not sum(case,zero))
        assert v.is_zero()==ok
        st['hit' if ok else 'miss']+=1
        st['rep']+=len(set(case))<d
        st['O']+=zero in case
        return v
    for seq in cases:
        result(seq)
    assert all(h(T)==prepare_cache for T,prepare_cache in values.items())
    if not interpolate: return
    # Independent ordinary interpolation of the untruncated product.
    D=d*(L-1)
    e=1
    q=int(k.cardinality())
    while q**e<=D: e+=1
    if e==1:
        K,emb=k,lambda x:x
    else:
        K=GF(q**e,name='b')
        emb=k.embeddings(K)[0]
        st['extended']+=1
    nodes=list(K)[:D+1]
    V=matrix(K,[[z**i for i in range(D+1)] for z in nodes])
    AA=matrix(K,[[emb(x) for x in row] for row in A.rows()])
    C=AA*V.inverse()[:L,:]
    vals={T:[sum(emb(f[i])*z**i for i in range(L)) for z in nodes] for T,f in values.items()}
    small=[zero,nonzero,-nonzero]
    for case in product(small,repeat=d):
        c=[prod([vals[T][j] for T in case],K.one()) for j in range(D+1)]
        test=C*matrix(K,D+1,1,c)
        ref=result(case)
        assert [emb(t) for t in ref.list()]==test.list()
        st['interpolated']+=1
    st['tables']+=1


def main():
    set_random_seed(341979)
    st=Counter()
    cases=[(4,[0,0,1,0,0]),(8,[1,0,0,0,1]),(9,[0,1,0,0,1]),
           (16,[1,1,0,0,1]),(7,[0,0,0,0,2]),(11,[2,1,3,0,10]),
           (13,[0,0,0,0,4]),(17,[0,0,0,2,2]),(19,[0,0,0,1,2]),
           (23,[0,0,0,1,9]),(27,[0,2,0,0,1]),(29,[0,0,0,1,8])]
    for q,coeff in cases:
        k=GF(q,name='a')
        E=EllipticCurve(k,coeff)
        p=int(k.characteristic())
        N=int(E.cardinality())
        while N%p==0: N//=p
        if N==1: continue
        M=N*(5 if p!=5 else 7)
        pts=[T for T in E.points() if not M*T][:10]
        st['models']+=1
        st['no_global_inverse']+=int(k.characteristic().parent()(M).gcd(q-1)!=1)
        for d in (1,2,3,4,7,9):
            example(E,M,pts,d,st,interpolate=(d==3 and q<=16))
    assert min(st['extended'],st['no_global_inverse'],st['p_repeat'])>0
    print('Models={models}, annihilator not invertible modulo q-1:{no_global_inverse}.'.format(**st))
    print('Zero sums={hit}, nonzero sums={miss}, repeated points={rep}, with origin={O}, designated p-fold repeats={p_repeat}.'.format(**st))
    print('Interpolation tables={tables} (extensions={extended}), all scalar coordinates compared on {interpolated} choices.'.format(**st))
    print('PASS')


if __name__=='__main__':
    main()
