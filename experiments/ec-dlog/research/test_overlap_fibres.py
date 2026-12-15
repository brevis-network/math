"""Exact small fields for overlap-fibres.md. No discrete log calls."""
from collections import Counter, defaultdict
from itertools import product
from sage.all import EllipticCurve, GF, PolynomialRing, set_random_seed


def schedule(m, s, d):
    b=d*((s+d-1)//d)
    assert d<=s and m>=b
    a=[j*m//b for j in range(s)]
    k=[i*m//d for i in range(d)]
    assert len(set(a))==s
    choices=set()
    for i,j in product(range(d),range(s)):
        h=(k[i]+a[j])%m
        choices.add(h)
        c=((i*(b//d)+j)%b)*m//b
        assert h==c or h==(c-1)%m
    assert len(choices)<=2*b
    return a,k,len(choices)


def polynomials(F,A,B):
    T=PolynomialRing(F,'X')
    x=T.gen()
    f=x**3+A*x+B
    def params(r):
        L=A+3*r*r
        M=B-2*r**3
        D=L*x+M
        assert f-D==(x-r)**2*(x+2*r)
        c=8*A**3+36*A*A*r*r+27*B*B-108*B*r**3
        Q=(-4*A**3-27*B**2)+c*x-4*L**3*x*x
        assert (1-x)*Q==-4*(A-x*L)**3-27*(B-x*M)**2
        assert Q(1)==-108*r**3*f(r)
        assert c**2+16*L**3*Q(0)==-27*(2*A*r+3*B)**3*(8*r**3+2*A*r-B)
        if L:
            assert f.resultant(D)==-f(r)**2*(8*r**3+2*A*r-B)
        return D,Q
    return f,params


def frob(Q,e):
    return Q.parent()([v**e for v in Q.list()])


def case(p,m,s,d,roots,special):
    F=GF(p**m,'a')
    t=F.gen()
    q=p**m
    a,k,width=schedule(m,s,d)
    for c in range(1,400):
        A=(t+F.from_integer(c)) if special!='A0' else F.zero()
        B=(t**2+F.from_integer(c+1)) if special!='B0' else F.zero()
        if 4*A**3+27*B**2==0: continue
        f,params=polynomials(F,A,B)
        if len(f.roots())==roots:break
    else:raise AssertionError('no model')
    E=EllipticCurve(F,[A,B])
    for number in range(1,min(q,500)):
        r=F.from_integer(number)
        D,Q=params(r)
        if not (D.degree()==1 and f.gcd(D)==1 and Q(1) and Q.discriminant()): continue
        forms=[frob(Q,p**((-e)%m)) for e in a]
        if any(forms[i].gcd(forms[j])!=1 for i in range(s) for j in range(i)): continue
        break
    else:raise AssertionError('no r')
    covers=defaultdict(list)
    for P in E.points():
        if P.is_zero():continue
        x,y=P.xy()
        if D(x):covers[f(x)/D(x)].append(P)
    assert max(map(len,covers.values()))<=6
    # Enumerate the open cover by the fibres on E; verify its inverse twists.
    tables=[]
    params_seen=set()
    count=0
    mappers=[(frob(f,p**((-e)%m)),frob(D,p**((-e)%m))) for e in a]
    for u in list(covers):
        if not u or u==1 or any(not q0(u) for q0 in forms): continue
        lists=[covers.get(u**(p**h),[]) for h in a]
        if any(not v for v in lists): continue
        params_seen.add(u)
        for j in range(s):
            f0,d0=mappers[j]
            for P in lists[j]:
                x,y=P.xy()
                xx,yy=x**(p**((-a[j])%m)),y**(p**((-a[j])%m))
                assert yy**2==f0(xx)==u*d0(xx)
                assert xx**(p**a[j])==x and yy**(p**a[j])==y
                assert y and (f-D)(x)
        for pp in product(*lists):
            tables.append((u,pp))
            count+=1
    assert count>0 and len(params_seen)*6**s>=count
    assert count>=q+1-(2+(2*s+1)*6**s)*q**.5-(2*s+3)*6**s
    # Exact square identities in the base of the family with shared radicals.
    T=f.parent()
    S=T.gen()
    checks=0
    for u,pp in tables[:24]:
        powers={}
        for i,j in product(range(d),range(s)):
            x,y=pp[j].xy()
            h=(k[i]+a[j])%m
            right=1+(S-1)/u**(p**h)
            assert h not in powers or powers[h]==right
            powers[h]=right
            assert right(1)==1 and right(0)
            rhs=(f(x)-D(x))**(p**k[i])+S*D(x)**(p**k[i])
            assert y**(2*p**k[i])*right==rhs
            RR=r**(p**k[i])
            X=x**(p**k[i])
            assert rhs(0)==(X-RR)**2*(X+2*RR)
            assert rhs(0)/(12*RR)**3==((X-RR)/(12*RR))**3+((X-RR)/(12*RR))**2/4
            checks+=1
        assert len(powers)==width
    # Exact two-table collision count on a symmetric sample. The independent
    # toy-group character checks are in test_overlap_seeds.py.
    zeros=[]
    for z in [(1,)+(0,)*(s-1), (1,)*s, tuple(range(1,s+1))]:
        vals=[]
        for u,pp in tables:
            acc=E(0)
            for coeff,P in zip(z,pp):
                acc+=coeff*P
            vals.append(acc)
        h=Counter(vals)
        assert all(h[T]==h[-T] for T in h)
        zero=sum(v*v for v in h.values())
        assert zero==sum(h[-T] for T in vals)
        same=Counter((u,V) for (u,_),V in zip(tables,vals))
        assert sum(v*v for v in same.values())<=zero
        zeros.append(zero)
    print(f'{p}^{m} 2-roots={roots} s={s} d={d} radicals={width}/{s*d} '
          f'parameters={len(params_seen)} points={count} lift_checks={checks} pair_zeros={zeros}')


def identities():
    cnt=good=0
    for p in (5,7,11,13,17,19):
        F=GF(p)
        for A,B in product(F,repeat=2):
            if 4*A**3+27*B**2==0:continue
            f,params=polynomials(F,A,B)
            for r in F:
                D,Q=params(r)
                cnt+=1
                if r and D.degree()==1 and f.gcd(D)==1 and Q(1) and Q.discriminant():
                    assert Q(0)
                    good+=1
    print(f'Polynomial checks: {cnt} triples, {good} nondegenerate')


def main():
    set_random_seed(20261215)
    identities()
    widths=[]
    for s in range(1,23):
        for d in range(1,s+1):
            for m in range(2*s,2*s+10):
                widths.append((schedule(m,s,d)[2],s*d))
    print('Schedules:',len(widths),'distinct vs independent:',sum(x for x,y in widths),sum(y for x,y in widths))
    for args in [(5,5,3,2,0,''),(7,4,2,2,1,''),(11,3,2,1,3,''),(11,4,3,2,0,''),
                 (13,3,2,2,1,''),(7,5,4,2,3,'A0'),(5,6,4,3,1,'B0')]:
        case(*args)


if __name__=='__main__':
    main()
