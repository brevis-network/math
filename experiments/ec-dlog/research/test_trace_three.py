"""Toy arithmetic for trace-three.md. Fixed models and predetermined small samples."""
from collections import Counter
from itertools import product
from math import lcm
from sage.all import EllipticCurve, GF, ZZ, gcd, factor, matrix, vector, set_random_seed

B=GF(2)


def test(m,b_index,c_index,h,st):
    q=2**m
    r=m-1
    u=m.bit_length()-1
    n=(q-2)//2
    N=2*n
    assert 2**u==m and (q-1)%r==0
    F=GF(q,'a',modulus='minimal_weight')
    b=F.from_integer(b_index)
    c=F.from_integer(c_index)
    E=EllipticCurve(F,[1,b,0,0,c*c])
    assert E.j_invariant().minpoly().degree()==m and E.cardinality()==N
    K=GF(2**(2*m*r),'b',modulus='minimal_weight')
    qr=int(K.cardinality())
    assert (qr-1)%n==0
    root=min(F.modulus().change_ring(K).roots(multiplicities=False),key=lambda x:tuple(x._vector_()))
    cast=lambda x: F(x).polynomial().change_ring(K)(root)
    EK=EllipticCurve(K,[1,cast(b),0,0,cast(c*c)])
    castpoint=lambda P: EK(cast(P[0]),cast(P[1])) if P else EK(0)
    sigma=lambda x:x**q
    if m==4:
        points=sorted(E.points(),key=lambda P:tuple(z.to_integer() for z in P))
        G=next(P for P in points if P.order()==N)
    else:
        G=None
        for i in range(1,100):
            candidates=E.lift_x(F.from_integer(i),all=True)
            if candidates and all((N//int(l))*candidates[0] for l,j in factor(N)):
                G=candidates[0]
                break
    assert G and not N*G
    A=2*G
    first=castpoint(A)
    def root_as(v):
        # Fixed choice of a root for reproducibility.
        from sage.all import PolynomialRing
        Z=PolynomialRing(K,'z').gen()
        roots=(Z*Z+Z+v).roots(multiplicities=False)
        assert len(roots)==2
        return min(roots,key=lambda x:tuple(x._vector_()))
    z0=root_as(cast(b))
    gamma=z0
    assert sigma(gamma)==gamma+1
    zeta=cast(next(F.from_integer(i) for i in range(1,q) if F.from_integer(i)**r==1
                   and all(F.from_integer(i)**j!=1 for j in range(1,r))))
    theta=None
    for j in range(1,2*m*r):
        a=K.gen()**j
        a+=a**(q**r)
        v=K(0)
        for i in range(r):
            v=sigma(v)+zeta**i*a
        if v:
            theta=v
            break
    assert theta and sigma(theta)==zeta*theta
    alpha=theta*gamma
    beta=cast(c)/alpha
    def orb(v):
        ans=[v]
        for i in range(1,2*r):ans.append(sigma(ans[-1]))
        assert sigma(ans[-1])==v
        return ans
    pairs=list(zip(orb(alpha),orb(beta)))
    assert len(set(pairs))==2*r
    bits=lambda x:vector(B,x._vector_())
    rows=matrix(B,[bits(x).concatenate(bits(y)) for x,y in pairs])
    rho=rows.rank()
    assert rho<=4*u
    assert matrix(B,[rows[i]+rows[(i+1)%(2*r)] for i in range(2*r)]).rank()==rho
    rel=rows.left_kernel().basis()
    primes=[int(l) for l,j in factor(n)]
    def order(z):
        assert z**n==1
        u=n
        for l in primes:
            while u%l==0 and z**(u//l)==1:u//=l
        return u
    def character(P,T):
        if not P:return K(1)
        return P.tate_pairing(T,ZZ(n),1,q=qr)
    def compatible(Z):
        seq=orb(Z)
        return all(not sum((z for z,f in zip(seq,row) if f),K(0)) for row in rel)
    poles=list(map(F.from_integer,range(2*h)))
    seeds=range(q) if m==4 else range(2*h,2*h+8)
    count=bad=0
    for seed in seeds:
        X=F.from_integer(seed)
        if X in poles: continue
        count+=1
        table=[]
        values=[]
        for j in range(h):
            L=cast((X-poles[2*j])/(X-poles[2*j+1]))
            rhs=alpha*L+beta/L
            assert not rhs.trace()
            z=root_as(rhs)
            assert compatible(z)!=compatible(z+1)
            if not compatible(z): z+=1
            assert all(y*y+y==a*L+b0/L for (a,b0),y in zip(pairs,orb(z)))
            T=EK(alpha*L,alpha*L*(z+z0)+cast(c))
            assert -T==EK(alpha*L,alpha*L*(z+z0+1)+cast(c))
            chi=character(first,T)
            assert chi*character(first,-T)==1
            for l in primes:
                psi=((n//l)*first).tate_pairing(T,ZZ(l),1,q=qr)
                assert (chi**(n//l))==psi
                st['directions']+=1
            table.append(T)
            values.append(chi)
            st['anchors']+=1
        period=lcm(*(order(x) for x in values))
        if period!=n:
            bad+=1
        st['good']+=int(period==n)
        if m==4 and seed>1:
            for P in set(2*R for R in points):
                g=[character(castpoint(P),T) for T in table]
                e=lcm(*(order(x) for x in g))
                if e*P:
                    assert period!=n
                    continue
                assert e==int(P.order())
                for Q in set(2*R for R in points):
                    y=[character(castpoint(Q),T) for T in table]
                    out=next((i for i in range(e) if all(t**i==v for t,v in zip(g,y))),None)
                    if out is not None and out*P!=Q:out=None
                    assert out==next((i for i in range(e) if i*P==Q),None)
                    st['targets']+=1
    assert count and count>bad
    print('m=%2d c=%d r=%d rank=%d shifts=%d seeds=%d missed=%d odd-order=%d'%
          (m,c_index,r,rho,h,count,bad,n),flush=True)


def main():
    set_random_seed(6131)
    st=Counter()
    for args in [(4,8,8,1),(4,8,8,2),(4,8,10,2),(16,2048,2304,2),(16,2048,2461,2)]:
        test(*args,st)
    print('Compatible anchors={anchors}, prime directions={directions}, full odd-component checks={good}, target comparisons={targets}.'.format(**st))
    print('PASS')


if __name__=='__main__':main()
