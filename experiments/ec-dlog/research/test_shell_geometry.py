"""The Gaussian projection: cusp orders and total degree by two different counts."""
from math import gcd,isqrt


def tot(n):
    return sum(gcd(j,n)==1 for j in range(n))


def degree(B):
    J=B*B
    f=0
    for d in range(1,B+1):
        if B%d:continue
        f+=tot(d)*tot(B//d)
        if d>=2 and all(d%j for j in range(2,isqrt(d)+1)):
            J=J//(d*d)*(d*d-1)
    assert (J-f)%16==0
    return (J-f)//16


def short(x,B):
    return (x+B//2)%B-B//2


def check(A):
    B=A*A+1
    U={1,A,B-A,B-1}
    D=degree(B)
    # Twice the orders on X(2B), before subtracting the common order.
    even=[]
    odd=[]
    root=[]
    for k in range(B):
        u=short(k,B)
        v=short(A*k,B)
        R=u*u+v*v
        assert R%B==0
        even.append(2*R//B)
        S=(B-2*abs(u))**2+(B-2*abs(v))**2
        assert S%(2*B)==0
        odd.append(S//(2*B))
        assert (R==B)==(k in U)
        # Actual square lattice positions for the smallest term.
        x=(u+A*v)//B
        y=(A*u-v)//B
        assert (x+A*y)%B==k and x*x+y*y==R//B
        root.append((x,y))
    # Build each actual cusp (including non-units and odd a*c) up to sign.
    even_mult=[0]*B
    odd_mult=[0]*B
    branch=total=0
    for a in range(2*B):
        g=gcd(a,B)
        j=a%B
        m=min(odd[(a*z)%B] for z in range(B))
        assert m==g
        S={z for z in range(B) if even[a*z%B]==2}
        assert bool(S)==(g==1)
        for c in range(2*B):
            if gcd(a,c,2*B)!=1:continue
            if (a,c)>((-a)%(2*B),(-c)%(2*B)):continue
            total+=1
            if a*c%2:
                odd_mult[j]+=1
            else:
                even_mult[j]+=1
                if g==1:
                    inv=pow(a,-1,B)
                    assert S=={k*inv%B for k in U}
                    if S==U:branch+=1
    assert branch==4*B
    assert sum(odd_mult)*3==total
    assert sum(even_mult)==2*sum(odd_mult)
    for z in range(B):
        n=0
        for j in range(B):
            n+=even_mult[j]*even[j*z%B]
            n+=odd_mult[j]*(odd[j*z%B]-gcd(j,B))
        assert n==2*branch*D,(A,B,n,branch,D,z)
    # Check transformations yielding the same small branch.
    maps=set()
    for u in sorted(U):
        for c in range(B):
            for s in [0,1]:
                a=u+((1-s-u)%2)*B
                d0=pow(u,-1,B)
                d=d0+((1-s-d0)%2)*B
                b=B*s
                y=c+((s-c)%2)*B
                assert (a*d-b*y)%(2*B)==1
                assert a*b%(2*B)==0
                M=(a,b,y,d)
                maps.add(min(M,tuple((-x)%(2*B) for x in M)))
    assert len(maps)==branch
    return total,branch,D


if __name__=='__main__':
    total=0
    for A in range(2,33,2):
        B=A*A+1
        ans=check(A)
        total+=ans[0]
        print("A",A,"B",B,"cusps, infinity branch, degree",ans)
    print("all cusps",total)
    print("PASS")
