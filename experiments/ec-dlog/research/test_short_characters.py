"""Finite tests of short-characters.md and split-fields.md on toy rings.

No numerical theta routine is used.  The small identities are evaluated exactly
in independent integer or field arithmetic, including non-scalar idempotents.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, lcm, prod
from sage.all import (GF, PolynomialRing, prime_range, prime_divisors,
                      power_mod, set_random_seed, ZZ)


def digit_mass():
    # Signed two-coordinate shell table from joint-windows.md, reduced mod 7.
    p=7
    tags=Counter()
    for a,b,c,d in product(range(-8,9),repeat=4):
        norm=a*a+b*b+c*c+d*d
        if norm in (0,2,66):
            tags[a+2*b,c+2*d]+={0:1,2:-15,66:5}[norm]
    tags={key:val%p for key,val in tags.items() if val%p}
    tab=defaultdict(list)
    for (x,y),w in tags.items():tab[x%5,y%5].append((x,y,w))
    assert len(tab)==25 and all(sum(t[-1] for t in s)%p==1 for s in tab.values())
    n=0
    F=GF(p)
    for k in range(-12,13):
        for j in range(-12,13):
            mass=0
            # Two levels. The second residue includes the carry of the first.
            for x,y,w in tab[k%5,j%5]:
                hi=(k-x)//5,(j-y)//5
                for x1,y1,w1 in tab[hi[0]%5,hi[1]%5]:
                    v=(hi[0]-x1)//5,(hi[1]-y1)//5
                    assert x+5*x1+25*v[0]==k and y+5*y1+25*v[1]==j
                    assert max(map(abs,v))<=8
                    mass+=w*w1
            assert mass%p==1
            n+=1
    # A full one-level digit query with a signed outer digit.
    cases=0
    for i in range(-4,5):
        for M,G,H in [(6,F(3),F(5)),(24,F(2),F(3)),(18,F(6),F(2))]:
            a=G**i/H
            actual=F.zero()
            for j in range(M):
                low=j%5
                high=j//5
                for x,y,w in tab[low,high]:
                    z,t=(low-x)//5,(high-y)//5
                    actual+=w*a**x*(a**5)**z*(a**5)**y*(a**25)**t
            assert actual==sum(a**j for j in range(M))
            assert actual/M==int(a==1)
            cases+=1
    print('tables: two-level carry vectors',n,'one-level full sums',cases,
          'signed support',len(tags))


def lifted():
    # A product of residue fields over a nonprime field.
    F=GF(13**2,'a')
    a=F.gen()
    R=PolynomialRing(F,'z')
    z=R.gen()
    roots=[a,a+1,2*a+3]
    f=prod(z-x for x in roots)
    G=F(4)
    assert G.multiplicative_order()==6
    H=R.lagrange_polynomial([(x,G**i) for x,i in zip(roots,(0,2,5))])
    T=PolynomialRing(ZZ,names=('t','v'))
    t,v=T.gens()
    def lift(h):
        return sum(int(c)*t**i*v**j for j,b in enumerate(R(h).list())
                   for i,c in enumerate(b.polynomial().list()))
    def red(h):
        return sum(F(c)*a**i*z**j for (i,j),c in h.dict().items())%f
    # Absorb long signed coefficients before the lift, then impose
    # positive exponents to permit even zero base evaluations.
    Hinv=H.inverse_mod(f)
    assert H*Hinv%f==1
    base=[R(G**(-35)),(G**(-41)*Hinv)%f]
    lifted_bases=list(map(lift,base))
    shifts=[16,3]
    compensation=(base[0]**shifts[0]*base[1]**shifts[1])%f
    assert compensation.gcd(f)==1
    hits=0
    for i in range(-3,4):
        D=sum(lifted_bases[0]**(shifts[0]+i*j)*lifted_bases[1]**(shifts[1]+j)
              for j in range(6))
        assert red(D)==compensation*sum((G**(-35*i-41)*Hinv)**j for j in range(6))%f
        Tval=(red(D)*compensation.inverse_mod(f)/F(6))%f
        assert (Tval*Tval-Tval)%f==0
        assert [Tval(x) for x in roots]==[int(G**(-35*i-41)==H(x)) for x in roots]
        hits+=int(Tval!=0)
    print('integral lift: 7 signed queries in a two-level product algebra, nonzero idempotents',hits)


def split():
    tables=probes=separators=early=proper=worst=0
    for p0 in prime_range(5,102):
        p=int(p0)
        for U in [1,2,3,5,7,9,11]:
            if U>=p: continue
            order=1
            # This is only the finite test oracle for the order-increase count.
            for u in range(2,U+1):
                if pow(u,order,p)==1:continue
                s=next(j for j in range(1,p) if pow(u,j,p)==1)
                new=lcm(order,s)
                assert new>=2*order
                order=new
            cofactor=(p-1)//order
            tags={pow(i,cofactor,p) for i in range(1,p)}
            assert len(tags)==order
            tables+=1
            proper+=int(1<order<p-1)
            for x,y in combinations(range(p),2):
                seen=set()
                for a in range(cofactor+1):
                    X=(x+a)%p
                    Y=(y+a)%p
                    probes+=1
                    if X*Y==0:
                        early+=1
                        break
                    rat=(X*pow(Y,-1,p))%p
                    assert rat not in seen
                    seen.add(rat)
                    if pow(X,cofactor,p)!=pow(Y,cofactor,p):
                        separators+=1
                        break
                    assert rat in range(1,p) and pow(rat,cofactor,p)==1
                else:raise AssertionError('no separation')
                worst=max(worst,a+1)
    assert proper and early and separators
    print('subgroups',tables,'proper nontrivial',proper,'probes',probes,
          'zero splits',early,'power splits',separators,'longest scan',worst)


def components():
    # Use polynomial arithmetic with powers over a reducible algebra,
    # and compare to the independently known CRT components.
    C=Counter()
    for p,m,ordr,exps,degs in [
            (13,1,3,(0,1,0,2),(1,2,3,4)),(7,2,2,(0,1,1),(1,2,3)),
            (11,2,5,(0,0,4,3),(1,2,3,4)),(17,1,4,(0,1,2,3),(1,2,3,4))]:
        F=GF(p**m,'u')
        R=PolynomialRing(F,'x')
        fs=[R.irreducible_element(d,algorithm='first_lexicographic') for d in degs]
        f=prod(fs)
        g=F(int(GF(p).multiplicative_generator()))**((p-1)//ordr)
        assert g.multiplicative_order()==ordr
        H=sum((f//w)*(f//w).inverse_mod(w)*g**e for w,e in zip(fs,exps))%f
        assert power_mod(H,p,f)==H
        for i in range(ordr):
            G=g**i*H.inverse_mod(f)%f
            I=(sum(power_mod(G,j,f) for j in range(ordr))/F(ordr))%f
            assert (I*I-I)%f==0
            assert [I%w for w in fs]==[int(i==e) for e in exps]
            C['components']+=len(fs)
            if I:
                F1=f.gcd(H-g**i)
                assert F1==prod(w for w,e in zip(fs,exps) if e==i)
                assert F1!=1 and F1!=f
                C['splits']+=1
            else:C['empty']+=1
    print('split algebra: component checks',C['components'],'nontrivial factors',
          C['splits'],'empty outputs',C['empty'])


def towers():
    checks=0
    for p,h in [(2,6),(2,12),(3,6),(5,4),(7,3),(2,10),(3,8),(11,2)]:
        F=GF(p**h,'u')
        a=F.multiplicative_generator()
        x=F.zero()
        for r in prime_divisors(h):
            r=int(r)
            e=r
            while h%(e*r)==0:e*=r
            z=a**((p**h-1)//(p**e-1))
            assert z**(p**e)==z and z**(p**(e//r))!=z
            x+=z
        assert x.minpoly().degree()==h
        checks+=1
    print('single power bases across towers',checks)


if __name__=='__main__':
    set_random_seed(531)
    # The two-component example in split-fields.md.
    p=17
    assert [pow(2,j,p) for j in range(8)]==[1,2,4,8,16,15,13,9]
    assert all(pow(x,2,p)==4 for x in (2,15))
    assert [pow(x+1,2,p) for x in (2,15)]==[9,1]
    assert [(5+2*x-pow(2,j,p))%p==0 for j in (7,0) for x in (2,15)]==[True,False,False,True]
    digit_mass()
    lifted()
    split()
    components()
    towers()
