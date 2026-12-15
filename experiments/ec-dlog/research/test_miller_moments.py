"""Bounded checks of the moment transfer matrices. Finite toy equations only."""
from collections import Counter
from itertools import product
from sage.all import GF, EllipticCurve, PolynomialRing, matrix, vector, prod, set_random_seed


def transitions(ground,R,terms):
    p=int(ground.characteristic())
    Q=int(ground.cardinality())
    a=int(ground.degree())
    k=R.base_ring()
    b=int(k.degree())
    v=R.ngens()
    H=1+b//a*max(sum(max(0,int(f.total_degree() if v>1 else f.degree())) for f,e in A) for c,A in terms)
    L=list(product(range(H+1),repeat=v))
    start=[i for i,e in enumerate(L) if min(e)>0]
    table=[]
    exponents=list(product(range(p),repeat=v))
    for c,A in terms:
        layers=[R.one() for j in range(a)]
        for f,e in A:
            if not e:continue
            e=1+(int(e)-1)%(p**b-1)
            for j in range(b):
                e,t=divmod(e,p)
                if not t:continue
                f1=R({w:c0**(p**j) for w,c0 in f.dict().items()})
                layers[j%a]*=f1**t
        data=[]
        for layer in layers:
            step={}
            dic={(tuple(map(int,e)) if v>1 else (int(e),)):c1 for e,c1 in layer.dict().items()}
            for z in exponents:
                M=matrix(k,len(L),len(L),sparse=True)
                for i,u in enumerate(L):
                    for w,c1 in dic.items():
                        y=tuple(a0+b0+c0 for a0,b0,c0 in zip(w,u,z))
                        if any(i0%p for i0 in y):continue
                        e0=tuple(j//p for j in y)
                        assert max(e0)<=H
                        j=0
                        for digit in e0:j=(H+1)*j+digit
                        assert L[j]==e0
                        M[i,j]=c1
                step[z]=M
            data.append(step)
        table.append((c,data))
    def moment(t):
        idx=[tuple((w//p**j)%p for w in t) for j in range(a)]
        ans=k.zero()
        for c,data in table:
            M=prod(data[j][z] for j,z in enumerate(idx))
            ans+=c*sum(M[i,i] for i in start)
        return (-1)**v*ans
    return moment,table,start


def run_small(ground,R,terms,st,embedding=None):
    k=R.base_ring()
    v=R.ngens()
    if embedding is None:embedding=k
    vals=[embedding(x) for x in ground]
    top=int(ground.cardinality())
    def func(x):
        return sum(c*prod(f(*x)**e for f,e in A) for c,A in terms)
    actual=[(x,func(x)) for x in product(vals,repeat=v)]
    moment,table,start=transitions(ground,R,terms)
    for t in product(range(top),repeat=v):
        ref=sum(prod(y**e for y,e in zip(x,t))*a for x,a in actual)
        assert ref==moment(t)
        st['moments']+=1
    if v>1:return
    seq=[((),[matrix.identity(k,len(table[0][1][0][(0,)].rows())) for a in terms])]
    p=int(ground.characteristic())
    for i in range(int(ground.degree())):
        cand=[(digits+(j,),[mat*data[i][(j,)] for mat,(c,data) in zip(M,table)])
              for digits,M in seq for j in range(p)]
        mat=matrix(k,[sum([list(a.list()) for a in M],[]) for digits,M in cand])
        piv=mat.transpose().pivots()
        st['discard']+=len(cand)-len(piv)
        seq=[cand[j] for j in piv]
    found=[sum(w*p**i for i,w in enumerate(dgs)) for dgs,M in seq
           if sum(c*sum(b[ix,ix] for ix in start) for b,(c,_) in zip(M,table))]
    assert bool(found)==any(y for x,y in actual)
    if found:assert moment((found[0],))
    st['span']+=1


def sparse(k,st):
    vals=list(k)
    R=PolynomialRing(k,names=('X',),order='lex')
    x=R.gen()
    for n in (1,2,3):
        weights=[(vals[i+1],vals[(i*3+1)%(len(vals)-1)+1]) for i in range(n)]
        if n==2:weights[1]=(weights[1][0],weights[0][1])
        q=int(k.cardinality())
        terms=sum(([(w,[]),(-w,[(x-a,q-1)])] for a,w in weights),[])
        moment=transitions(k,R,terms)[0]
        t=next(j for j in range(q) if moment((j,)))
        m=[moment(((j+t-1)%(q-1)+1,) if j+t else (0,)) for j in range(2*n)]
        M=matrix(k,n,n,lambda i,j:m[i+j])
        h=M.rank()
        P=PolynomialRing(k,'T')
        poly=P(list(M[:h,:h].solve_right(vector(k,[-m[i+h] for i in range(h)])))+[k.one()])
        assert set(poly.roots(multiplicities=False))=={a for a,w in weights}
        st['sparse']+=1


def miller(k,a,b,s,st):
    """Use one variable point and a fixed safe second point."""
    E=EllipticCurve(k,[a,b])
    Q=int(k.cardinality())
    points=list(E.points())
    G=next(P for P in points if P and not s*P)
    R=PolynomialRing(k,names=('x','y'))
    x,y=R.gens()
    U=G
    lines=[]
    for digit in bin(s)[3:]:
        lines=[(f,2*i) for f,i in lines]
        for T in ([U,G] if digit=='1' else [U]):
            if not T:continue
            if not U:U=T; continue
            if T==-U:
                lines.append((x-T[0],1))
            else:
                slope=(3*U[0]**2+k(a))/(2*U[1]) if T==U else (U[1]-T[1])/(U[0]-T[0])
                lines.append((y-U[1]-slope*(x-U[0]),1))
                lines.append((x-(T+U)[0],-1))
            U+=T
    assert not U
    valid=[P for P in points if P and all(f(*P.xy()) for f,i in lines)]
    S=valid[0]
    h=prod(f(*S.xy())**e for f,e in lines)
    coeff=h**(-(Q-1)//s)
    eq=y*y-x**3-k(a)*x-k(b)
    common=[(f,Q-1) for f,i in lines]
    main=[(f,1+(e*((Q-1)//s)-1)%(Q-1)) for f,e in lines]
    terms=[(coeff,main+common),(-k.one(),common),(-coeff,main+common+[(eq,Q-1)]),(k.one(),common+[(eq,Q-1)])]
    func,_,_=transitions(k,R,terms)
    preferred=[]
    for P in valid:
        word=sum(c*prod(f(*P.xy())**e for f,e in factors) for c,factors in terms)
        val=G.tate_pairing(P-S,s,1,q=Q)-1 if P!=S else k.zero()
        assert val==word
        preferred.append((P,val))
        st['miller']+=1
        if val:st['nonzero']+=1
    assert any(v for P,v in preferred)
    for a0,b0 in [(0,0),(1,1),(3,2)]:
        ref=sum(v*P[0]**a0*P[1]**b0 for P,v in preferred)
        assert func((a0,b0))==ref
        st['miller_mom']+=1


def main():
    st=Counter()
    set_random_seed(61718)
    for q in (8,9,16,25,32):
        k=GF(q,name='a')
        R=PolynomialRing(k,names=('u',),order='lex')
        x=R.gen()
        a=k.gen()
        for t in [2*q+3,q-1,q**3-1]:
            run_small(k,R,[(a,[(x+a,t),(x*x+1,5)]),(k.one(),[(x,3)])],st)
        run_small(k,R,[(a,[(x,q)]),(-a,[(x,1)])],st)
        sparse(k,st)
    for q in (4,8,9):
        k=GF(q,name='a')
        R=PolynomialRing(k,names=('x','y'))
        x,y=R.gens()
        run_small(k,R,[(k.one(),[(x+y+1,11),(x,4)]),(k.gen(),[(x*y+k.gen(),q-1)])],st)
    k=GF(16,name='b')
    F=GF(4,name='a')
    R=PolynomialRing(k,names=('x',),order='lex')
    x=R.gen()
    h=F.modulus().change_ring(k).roots(multiplicities=False)[0]
    run_small(F,R,[(k.gen(),[(x+k.gen(),123456789)]),(k(1),[(x+1,255)])],st,
              lambda a:a.polynomial().change_ring(k)(h))
    miller(GF(7),0,2,3,st)
    print('Moment comparisons={moments}, span tests={span}, discarded prefixes={discard}, sparse support recoveries={sparse}.'.format(**st))
    print('Miller ratios={miller}, nontrivial={nonzero}, moments of masked ratios={miller_mom}.'.format(**st))
    print('PASS')


if __name__=='__main__':main()
