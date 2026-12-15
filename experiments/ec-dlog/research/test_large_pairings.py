"""Small models and exact combinatorics for large-pairings.md.

The toy checks use explicit small point sets, not any large-input solver.
"""
from collections import Counter, defaultdict
from itertools import product,combinations
from math import comb,gcd,lcm,prod
from sage.all import EllipticCurve, GF, PolynomialRing, set_random_seed, prime_range


def elementary(st):
    # Split three integer inputs while tracking all valuation vectors.
    def separate(values):
        F=[(z,tuple(int(j==i) for i in range(3))) for j,z in enumerate(values) if z>1]
        while True:
            v=next(((i,j,gcd(F[i][0],F[j][0]))
                    for i,j in combinations(range(len(F)),2) if gcd(F[i][0],F[j][0])>1),None)
            if v is None:break
            i,j,g=v
            b,w=F.pop(j)
            a,u=F.pop(i)
            if a>g:F.append((a//g,u))
            if b>g:F.append((b//g,w))
            F.append((g,tuple(x+y for x,y in zip(u,w))))
        assert tuple(prod(z**u[j] for z,u in F) for j in range(3))==values
        assert all(gcd(x[0],y[0])==1 for x,y in combinations(F,2))
        return F
    for p in (3,5,7,11):
        for a in range(1,9):
            for b in range(1,6):
                for x,y,z in [(1,1,1),(4,6,8),(16,20,6),(72,105,30),(13,17,19)]:
                    while x%p==0:x//=p
                    while y%p==0:y//=p
                    while z%p==0:z//=p
                    v=(p**(2*a)*x,p**a*y,p**(2*a+2*b)*z)
                    F=separate(v)
                    f,u=next(t for t in F if t[0]%p==0)
                    assert u[2]>=3 and u[0]==2*u[1] and f**3<=v[2]
                    st['bases']+=1
    # A projective line for each kernel character; the class X is v mod p.
    for p in (3,5,7):
        for a,b in [(1,1),(2,1),(2,2),(3,2)]:
            states=Counter()
            directions=set()
            for x,y in product(range(p**a),range(p**b)):
                if x==y==0: continue
                z,w=x,y
                c=1
                while (p*z)%(p**a) or (p*w)%(p**b):
                    z,w=p*z%(p**a),p*w%(p**b)
                    c+=1
                z,w=z//(p**(a-1)),w//(p**(b-1))
                if x%p or y%p:
                    states[(z,w,x%p,y%p)]+=1
                    if c<a and a>b:assert x%p==0 and y%p
                else:
                    directions.add((1,(w*pow(z,-1,p))%p) if z else (0,1))
            if b==1:assert len(directions)<=1
            line=lambda z,w:(1,(w*pow(z,-1,p))%p) if z else (0,1)
            for A,B,C,D in product(range(p),repeat=4):
                if (A*D-B*C)%p==0:continue
                isotropic=a==b and A==D==0 and (B+C)%p==0
                dirs={line(z,w) for z,w,x,y in states
                      if (z*(A*x+B*y)+w*(C*x+D*y))%p==0}
                if isotropic:
                    assert len(dirs)==p+1
                    st['scalar']+=1
                else:assert len(dirs)<=2
                st['kernels']+=1


def even_moments(st):
    for m in range(1,10):
        for h in range(1,4):
            total=sum(comb(m,k)*(2*k-m)**(2*h) for k in range(m+1))
            # Count tuples by the set of indices used an odd number of times.
            C=Counter({0:1})
            for _ in range(2*h):
                D=Counter()
                for v,a in C.items():
                    for j in range(m):
                        D[v^(1<<j)]+=a
                C=D
            assert total==2**m*C[0] and C[0]<=(2*h)**(2*h)*m**h
            st['moments']+=1
    for U in range(8,160):
        for h in range(1,U//8+1):
            assert 8**h*comb((U+3)//4,h)>=comb(U,h)
            st['subsets']+=1


def small_cosets(st):
    for p,m in [(2,5),(3,3),(7,2),(13,2)]:
        F=GF(p**m,'v')
        for U in range(2,p**m):
            a=0
            while p**(a+1)<=U:a+=1
            r=(U+p**a-1)//p**a
            S=[F.from_integer(j) for j in range(p**a*r)]
            dif={x-y for x in S for y in S}
            assert len(dif)<=2*len(S) and U<=len(S)<2*U
            for x in F:
                v=tuple(map(int,x._vector_()))
                assert (x in dif)==(not any(v[a+1:]) and min(v[a],p-v[a])<r)
                st['differences']+=1


def ss(st):
    # Prime models, a quartic twist, and checks of the Weil image on r-torsion.
    for q,a,b,r in [(13,1,4,7),(19,2,3,5),(37,1,5,19),(43,2,15,11),
                     (61,1,30,31),(11,0,1,3),(29,0,1,5),(19,1,0,5),
                     (43,1,0,11),(49,None,0,5),(121,None,0,61)]:
        F=GF(q,'u')
        L=GF(q*q,'w')
        emb=F.embeddings(L)[0]
        a=F.multiplicative_generator() if a is None else F(a)
        b=F(b)
        E=EllipticCurve(F,[a,b])
        EL=EllipticCurve(L,[emb(a),emb(b)])
        n=q+1
        assert E.cardinality()==n
        if r==3:
            # The assertion about x=0 must not be used for the 3-torsion.
            T=E(F.zero(),F.one())
            assert T and not 3*T
            st['edge']+=1
            continue
        if n%(r*r)==0:
            # Quartic twist may also be tested directly on its r-torsion.
            assert q==49
        P0=next(T for T in E.points() if T and not r*T)
        P=EL(emb(P0[0]),emb(P0[1]))
        def pi(T):return EL(T[0]**q,T[1]**q) if T else T
        if a and b:
            w=L.gen()
            zeta=(w-w**q)**2
            assert zeta**((q-1)//2)==-1
            # Write the twist directly in L, with a square root t=w-w^q.
            u0=w-w**q
            A=zeta**2*emb(a)
            B=zeta**3*emb(b)
            f=lambda x:x**3+A*x+B
            vals=Counter()
            points=set()
            for u in F:
                if not u:continue
                z=zeta*emb(u)**2
                if z==-1: continue
                x=-B*(1+z+z*z)/(A*z*(1+z))
                assert f(z*x)==z**3*f(x)
                st['swu']+=1
                X=x if f(x)**((q-1)//2)!=-1 else z*x
                vals[X]+=1
                assert f(X)**((q-1)//2)!=-1
                Y=f(X).sqrt()
                assert Y**q==Y
                T=EL(X/zeta,Y/u0**3)
                assert pi(T)==-T
                points.add(T)
            assert max(vals.values())<=8
            T=next((n//r)*V for V in points if (n//r)*V)
        elif not a:
            zeta=L.multiplicative_generator()**((q*q-1)//3)
            V=EL(zeta*P[0],P[1])
            T=pi(V)-V
            st['cubic']+=1
        elif q%4==3:
            i=L(-1).sqrt()
            T=EL(-P[0],i*P[1])
            st['quartic']+=1
        else:
            p=int(F.characteristic())
            assert p%4==3 and not a.is_square()
            v=emb(a)**(1-p)
            v=v.nth_root(4)
            assert v**(q-1)==-1
            T=EL(v**2*P[0]**p,v**3*P[1]**p)
            st['twist']+=1
        assert T and pi(T)==-T and not r*T
        g=P.weil_pairing(T,r)
        assert g!=1 and g**r==1
        for k in range(r):
            assert (k*P).weil_pairing(T,r)==g**k
            st['weil']+=1


def accumulate(st):
    # Simulate the incremental congruences in additive cyclic groups.
    for s in range(2,98):
        tests=[d for d in range(1,s+1) if s%d==0]
        for h in (tests,tests[::-1],tests[::2],tests[1::2]):
            e=1
            for order in h:
                if e%order==0:
                    st['skip']+=1
                else:
                    old=e
                    e=lcm(e,order)
                    assert e>=2*old and s%e==0
                    st['grow']+=1
            assert e==lcm(*h)


if __name__=='__main__':
    set_random_seed(37)
    st=Counter()
    elementary(st)
    even_moments(st)
    small_cosets(st)
    ss(st)
    accumulate(st)
    print('gcd-free cases',st['bases'],'bilinear forms',st['kernels'],
          'excluded scalar cases',st['scalar'])
    print('even moments',st['moments'],'subsets',st['subsets'],
          'coordinate difference tests',st['differences'])
    print('SWU identities',st['swu'],'cubic',st['cubic'],'quartic',st['quartic'],
          'quartic twist',st['twist'],'3-torsion boundary',st['edge'])
    print('Weil comparisons',st['weil'],'modulus growth',st['grow'],'skips',st['skip'])
