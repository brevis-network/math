"""Integer identities for the cyclotomic reductions. Only fixed toy examples."""
from math import gcd, isqrt, prod
from functools import lru_cache
from sage.all import (ZZ, GF, EllipticCurve, PolynomialRing,
                      cyclotomic_polynomial, divisors, euler_phi,
                      set_random_seed, legendre_symbol, prime_range)
R=PolynomialRing(ZZ,'z')
z=R.gen()

def trace(q,t,M):
    a,b=2,t
    for j in range(M):
        a,b=b,t*b-q*a
    return a


def char_data(q,t,M):
    D=4*q-t*t
    if D==0:return (0,0,1)
    for b in range(1,M+1):
        if D%b: continue
        u=isqrt(D//b)
        if u*u*b!=D or not ZZ(b).is_squarefree():continue
        f=b if b%4==3 else 4*b
        if M%f==0:return b,u,f
    return None


@lru_cache(None)
def period(b,d):
    f=b if b%4==3 else 4*b
    assert f and d%f==0
    phi=R(cyclotomic_polynomial(d))
    H=R.one()
    if b%2==0:
        H*=z**(d//8)+z**(d-d//8)
    sign=1
    for ell in ZZ(b).prime_divisors():
        ell=int(ell)
        if ell==2:continue
        G=sum(legendre_symbol(a,ell)*z**(a*d//ell) for a in range(1,ell))
        H=(H*G)%phi
        if ell%4==3:sign=-sign
    if sign==1:
        assert d%4==0
        H=(H*z**(d//4))%phi
    H=H%phi
    assert (H*H+b)%phi==0
    assert ((H(z**(d-1))+H)%phi)==0
    return H


def split(q,t,d,C,data):
    if data is None or d%data[2]!=0:return [C]
    b,u,_=data
    phi=R(cyclotomic_polynomial(d))
    if b==0:
        N=abs(int(phi(t//2)))
        assert N*N==C
        return [N,N]
    H=period(b,d)
    ans=[]
    den=2**int(euler_phi(d))
    for sign in (1,-1):
        A=int(phi.resultant(t+sign*u*H-2*z))
        assert A>0 and A%den==0
        ans.append(A//den)
    assert prod(ans)==C
    return ans


def blocks(q,t,M):
    data=char_data(q,t,M)
    raw={}
    refined={}
    for d0 in divisors(M):
        d=int(d0)
        count=1+q**d-trace(q,t,d)
        W=prod(x for h,x in raw.items() if d%h==0)
        assert count%W==0
        C=count//W
        raw[d]=C
        refined[d]=split(q,t,d,C,data)
        if data is not None and len(refined[d])==1:
            assert 2*euler_phi(d)<=euler_phi(M)
    assert prod(x for v in refined.values() for x in v)==1+q**M-trace(q,t,M)
    return raw,refined


def exact_period_checks():
    # Orthogonality and the square root for all supported discriminants.
    hit=0
    for b in range(1,121):
        if not ZZ(b).is_squarefree():continue
        f=b if b%4==3 else 4*b
        for d in range(f,121,f):
            H=period(b,d)
            phi=R(cyclotomic_polynomial(d))
            chi={}
            for a in range(1,d):
                if gcd(a,d)>1:continue
                test=R([0])
                for i,c in enumerate(H.list()):
                    if c:test+=c*z**((i*a)%d)
                rem=test%phi
                assert rem==H or rem==-H
                chi[a]=int(rem==H)*2-1
            assert sum(chi.values())==0 and chi[d-1]==-1
            assert all(chi[(x*y)%d]==chi[x]*chi[y] for x in chi for y in chi)
            hit+=1
    print('Exact square-root and character checks:',hit)


def finite_test():
    count=splitcount=common=repeat=0
    for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,31):
        for t in range(-isqrt(4*q),isqrt(4*q)+1):
            for M in range(1,37):
                raw,parts=blocks(q,t,M)
                count+=1
                tab=[a for v in parts.values() for a in v if a>1]
                common+=any(gcd(x,y)>1 for i,x in enumerate(tab) for y in tab[:i])
                repeat+=len(set(tab))<len(tab)
                splitcount+=sum(len(v)==2 for v in parts.values())
    print('Hasse interval triples:',count,'split blocks:',splitcount,
          'shared divisors:',common,'repeated blocks:',repeat)
    for q,t,d in [(11,4,7),(11,4,14),(13,6,4),(13,-5,9),(17,6,8),(11,0,6),(5,1,6)]:
        raw,parts=blocks(q,t,d)
        print('q0=%d trace=%d degree=%d total=%d last=%d pieces=%s'%
              (q,t,d,prod(raw.values()),raw[d],list(parts.values())))


def curve_test():
    # Point counts by direct enumeration in small extensions.
    count=0
    for q in (5,7,11,13):
        for A,B in ((1,1),(1,0),(0,1),(2,2),(3,4)):
            if (4*A**3+27*B**2)%q==0:continue
            E=EllipticCurve(GF(q),[A,B])
            t=q+1-sum(1 for P in E)
            for m in (2,3):
                K=GF(q**m,name='w')
                n=1+sum(1 if not (x**3+A*x+B) else 2*int((x**3+A*x+B).is_square()) for x in K)
                a,b=blocks(q,t,m)
                assert n==prod(a.values())==prod(x for v in b.values() for x in v)
                count+=1
    print('Extension point counts:',count)


def jacobi_examples():
    total={3:0,4:0}
    for q0 in prime_range(5,150):
        p=int(q0)
        eps=[int(legendre_symbol(i,p)) for i in range(p)]
        for degree in (3,4):
            if p%degree!=1:continue
            for a in range(1,p):
                t=-sum(eps[(x**3+(a if degree==3 else a*x))%p] for x in range(p))
                b,u,f=char_data(p,t,degree)
                assert f==degree and b==(3 if degree==3 else 1)
                _,pieces=blocks(p,t,degree)
                assert len(pieces[degree])==2
                total[degree]+=1
    print('Cubic and quartic character cases:',total[3],total[4])


if __name__=='__main__':
    set_random_seed(7543)
    exact_period_checks()
    finite_test()
    curve_test()
    jacobi_examples()
    print('PASS')
