"""Small fixed finite-field tests only. Checks relative descent and Tate detection."""
from collections import Counter
from itertools import combinations
from math import gcd
from sage.all import EllipticCurve, GF, PolynomialRing, set_random_seed


def one(q,d,l,ce,be,st,scalar=False):
    k = GF(q,name='a')
    K = k if d==1 else GF(q**d,name='v')
    if k.degree()==1 or d==1:
        embed=K
    else:
        root=min(k.modulus().change_ring(K).roots(multiplicities=False),
                 key=lambda t:t.to_integer())
        embed=lambda t:k(t).polynomial().change_ring(K)(root)
    c,b = ce(k.gen()),be(k.gen())
    eq = [1,c,0,0,b] if q%2==0 else [0,0 if scalar else 1,0,c,b]
    E=EllipticCurve(k,eq)
    EK=EllipticCurve(K,list(map(embed,eq)))
    assert E.j_invariant().minpoly().degree()==k.degree()
    assert not E.is_supersingular()
    assert (q**d-1)%l==0 and all((q**i-1)%l for i in range(1,d))
    points=list(E.points())
    N=len(points)
    assert N%l==0
    U=[EK(embed(T[0]),embed(T[1])) for T in points if T and not l*T]
    assert len(U)==(l**2-1 if scalar else l-1)
    lines=[]
    for T in U:
        if not any(T==i*R for R in lines for i in range(1,l)):
            lines.append(T)
    assert len(lines)==(l+1 if scalar else 1)
    def kernel(R,T):
        g=R.tate_pairing(T,l,1,q=q**d)
        assert g and g**l==1
        return g==1
    if scalar:
        assert all(kernel(R,R) for R in U)
        assert all(sum(kernel(R,S) for S in U)==l-1 for R in lines)
    V=PolynomialRing(K,'X')
    X=V.gen()
    A=EK.a_invariants()
    F=X if q%2==0 else X**3+A[1]*X**2+A[3]*X+A[4]
    assert F.is_squarefree()
    theta=K.gen() if d>1 else K(1)
    assert all(theta**(q**i)!=theta for i in range(1,d))
    fac=V(1)
    shifts=[]
    for t in k:
        if not t: continue
        a=embed(t)*theta
        tmp=fac
        for i in range(d):
            u=F(X+a**(q**i))
            if tmp.gcd(u)!=1: break
            tmp *= u
        else:
            fac=tmp
            shifts.append(a)
        if len(shifts)==8: break
    assert 3<=len(shifts)<=8
    assert fac.degree()==F.degree()*d*len(shifts) and fac.is_squarefree()
    assert all(t**q==t for t in fac.list())
    by_line=[[set() for a in shifts] for R in lines]
    any_valid=[set() for a in shifts]
    for x in k:
        for j,a in enumerate(shifts):
            w=embed(x)+a
            conj=[w**(q**i) for i in range(d)]
            if not F(w): continue
            if q%2:
                norm=K(1)
                for u in conj:norm*=F(u)
                assert norm**q==norm and norm**((q-1)//2) in (1,-1)
                ok=norm**((q-1)//2)==1
            else:
                val=sum(u+A[1]+A[4].sqrt()/u for u in conj)
                assert val**q==val
                ok=sum(val**(2**i) for i in range(k.degree()))==0
            ts=EK.lift_x(w,all=True)
            assert len(ts)==2*int(ok)
            st['indicators']+=1
            if not ok:continue
            any_valid[j].add(x)
            R,T=ts
            assert R==-T
            for Z in ts:
                orb=[EK(z,Z[1]**(q**i)) for i,z in enumerate(conj)]
                assert orb[-1][1]**q==Z[1] and len(set(orb))==d
                st['points']+=1
            hits=0
            for i,H in enumerate(lines):
                test=kernel(H,R)
                assert test==kernel(H,T)
                hits+=test
                if test:by_line[i][j].add(x)
                st['kernels']+=1
            if scalar: assert hits==1 or hits==l+1
    for row in by_line:
        good=set().union(*(z-f for z,f in zip(any_valid,row)))
        st['full']+=len(good)
        st['bad']+=q-len(good)
        for h in (1,2):
            if h==2 and d>1:continue
            for sub in combinations(row,h):
                num=len(set.intersection(*sub))
                r=h*d
                g=1+(r-1)*2**r
                excess=max(0,2**h*l**h*num-q-1)
                assert excess**2<=4*(1+l**h*(g-1))**2*q
                st['single' if h==1 else 'pair']+=1
    st['models']+=1
    st['lines']+=len(lines)
    st['nonprime']+=k.degree()>1
    st['tables']+=len(shifts)


def main():
    set_random_seed(17239)
    st=Counter()
    for args in [
        (32,2,3,lambda a:a,lambda a:a**3),
        (32,3,7,lambda a:a,lambda a:a**2+1),
        (32,4,5,lambda a:1,lambda a:a**3),
        (64,4,17,lambda a:a,lambda a:a**3),
        (27,2,7,lambda a:1,lambda a:a**2+2*a+2),
        (27,4,5,lambda a:1,lambda a:a**2),
        (47,3,61,lambda a:1,lambda a:22),
        (79,2,5,lambda a:1,lambda a:2),
        (79,3,7,lambda a:1,lambda a:2),
        (127,4,5,lambda a:1,lambda a:4),
    ]: one(*args,st)
    one(61,1,3,lambda a:0,lambda a:5,st,scalar=True)
    print('Models and degrees tested={models}, over nonprime fields={nonprime}, directions={lines}, shifts={tables}.'.format(**st))
    print('Norm/trace indicators={indicators}, descended points={points}, kernel pairs={kernels}.'.format(**st))
    print('Single bounds={single}, pair bounds={pair}, seeds detecting a given direction={full}, missed={bad}.'.format(**st))
    print('Self-pairing trivial on all 8 nonzero rational 3-torsion points of y^2=x^3+5 over F_61.')
    print('PASS')


if __name__=='__main__':
    main()
