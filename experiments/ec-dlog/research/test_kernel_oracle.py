"""Small cyclic kernels: evaluate the kernel polynomial from ordinary nets.

Compare the projected polynomial, five jets and a reconstructed normalized
isogeny against a direct product and direct group additions.
"""
from functools import lru_cache,reduce
from itertools import product
from operator import xor
from math import gcd,prod
from sage.all import GF,EllipticCurve,PolynomialRing,set_random_seed
from test_theta_projection import divs


def rank_two(x,y,u,v,A,B):
    # P=(x,y), S=(u,v). We require 2*y,2*v,x-u to be units.
    d=divs(x,y,A,B)
    g=divs(u,v,A,B)
    xp=((v-y)/(u-x))**2-x-u
    xm=((v+y)/(u-x))**2-x-u
    @lru_cache(None)
    def W(m,n):
        if m<0 or (m==0 and n<0):return -W(-m,-n)
        if m==0:return g(n)
        if n==0:return d(m)
        h=max(m,abs(n))
        if h<=2:
            if m==1 and abs(n)==1:return 1 if n>0 else u-x
            if m==2 and abs(n)==1:
                return x-xp if n>0 else -(x-xm)*(u-x)**2
            if m==1 and abs(n)==2:
                return u-xp if n>0 else (u-xm)*(u-x)**2
            slope=(v-y)/(u-x) if n>0 else -(v+y)/(u-x)
            return 2*(slope*(x-(xp if n>0 else xm))-y)*W(1,n//2)**4
        a,b=m%2,n%2
        if a==b==0:
            a,b=(0,2) if abs(n)<m else (2,0)
        dx,dy=(0,1) if abs(n)<m else (1,0)
        i,j=(m+a)//2,(n+b)//2
        k,l=(m-a)//2,(n-b)//2
        if max(abs(i)+dx,abs(j)+dy,abs(k)+dx,abs(l)+dy)>=h:
            # When |m|=|n| is 3 or 4 use the rank-one multiplication law.
            assert m==abs(n) and m<=4,(m,n)
            xs=xp if n>0 else xm
            slope=(v-y)/(u-x) if n>0 else -(v+y)/(u-x)
            ys=slope*(x-xs)-y
            return divs(xs,ys,A,B)(m)*W(1,n//m)**(m*m)
        return (W(i+dx,j+dy)*W(i-dx,j-dy)*W(k,l)**2-
                W(k+dx,l+dy)*W(k-dx,l-dy)*W(i,j)**2)/W(a,b)
    return W


def normalizer(P,A,B,M):
    x,y=P[0],P[1]
    W=divs(x,y,A,B)
    a=W(M+1)
    b=W(M+2)/(W(2)*a)
    h=a/b**((M+1)//2)
    assert h**2==b and h**(M+2)==a
    return h


def table(A,B,P,u,v,M,vec,roots,h,shift=False):
    R=u.parent()
    x,y=R(P[0]),R(P[1])
    if shift:
        slope=(y-v)/(x-u)
        xx=slope**2-x-u
        yy=slope*(x-xx)-y
        base=rank_two(x,y,xx,yy,A,B)
        def W(m,n):
            return base(m-n,n)*(x-xx)**(m*n-n*n)
    else:
        W=rank_two(x,y,u,v,A,B)
    scale=h**M/W(M,1)
    twists=[h**(-4*j*j)*scale**(4*j) for j in range(M)]
    items={}
    for j in range(M):
        for i in set(vec):
            m,n=i*j,i
            f=R(W(m,n))
            X=x*f**2-W(m+1,n)*W(m-1,n)
            items[j,i,0]=R(W(2*m,2*n))
            for a,r in enumerate(roots,1):
                items[j,i,a]=(X-r*f**2)**2-(3*r*r+A)*f**4
    def proj(U):
        return sum(twists[j]*prod(items[j,d,w] for d,w in zip(vec,U))
                   for j in range(M))
    return proj


def calibrate(A,B,P,M,vec,roots,h,R,e):
    x,y=(2*P)[0],(2*P)[1]
    proj=table(A,B,P,x-2*y*e,y-(3*x*x+A)*e,M,vec,roots,h)
    choices=[]
    units=0
    for U in product(range(4),repeat=len(vec)):
        if reduce(xor,(u for a,u in zip(vec,U) if a%2),0):continue
        s=R(proj(U)).lift()
        assert s[0]==0
        c=s[1]*(2*P[1])**(4*M)*h**(-16)/2
        choices.append((U,c))
        units+=int(bool(c))
    assert units and len(choices)==4**(len(vec)-1)
    return choices,units


def jets(A,B,P,M,vec,roots,h,U,c,T,R,e):
    f=lambda x:x**3+A*x+B
    v=T[1]
    # Solve x(2S)=X+e by Newton lifting from S=T.
    C=(2*T)[0]+e
    x=R(T[0])
    for _ in range(3):
        form=x**4-2*A*x**2-8*B*x+A*A-4*C*f(x)
        slope=4*x**3-4*A*x-8*B-4*C*(3*x**2+A)
        x-=form/slope
    y=R(v)
    for _ in range(3):y=(y+f(x)/y)/2
    assert y**2==f(x)
    assert (3*x*x+A)**2/(4*f(x))-2*x==C
    H=table(A,B,P,x,y,M,vec,roots,h)
    return H(U)/(c*(2*y)**M)


def velu(E,P,M,T):
    x,y=T[0],T[1]
    for j in range(1,M):
        V=j*P
        U=T+V
        x+=U[0]-V[0]
        y+=U[1]-V[1]
    return x,y


def recover(A,B,C,R,e,V,M):
    d=lambda v:R(R(v).lift().derivative())
    f=C**3+A*C+B
    r=d(V)/V
    X=M*C-4*f*d(r)-2*(3*C**2+A)*r
    X0=X.lift()[0]
    D=X-X0
    U=f*d(X)**2-X**3
    t=U.lift()[0]
    t1=U.lift()[1]/D.lift()[1]
    t2=(U-t-t1*D).lift()[2]/D.lift()[1]**2
    c=-t2/3
    a=t1-2*t2*X0-3*c*c
    b=t-t1*X0+t2*X0**2+c**3+a*c
    return c,a,b,X0-c,d(X).lift()[0]


def run(data,vec):
    p,a,b,x,y,M=data
    R0=PolynomialRing(GF(p),'u')
    z=R0.gen()
    f=z**3+a*z+b
    d=max(j.degree() for j,_ in f.factor())
    F=GF(p**(2*d if p>=11 else 4*d),'w')
    roots=sorted(f.change_ring(F).roots(multiplicities=False),key=str)
    A,B=F(a),F(b)
    E=EllipticCurve(F,[A,B])
    P=E(x,y)
    assert P.order()==M and M%2 and M%p and sum(i*i for i in vec)==M
    h=normalizer(P,A,B,M)
    S=PolynomialRing(F,'z')
    R=S.quotient(S.gen()**6,'e')
    e=R.gen()
    choices,nz=calibrate(A,B,P,M,vec,roots,h,R,e)
    U,c=next((u,t) for u,t in choices if t)
    H=[j*P for j in range(M)]
    xs=[T[0] for T in H[1:(M+1)//2]]
    err=checks=0
    seen=set()
    for i in range(p):
        for j in range(p):
            w=F.gen()+i+j*F.gen()**2
            if w in seen or not E.is_x_coord(w):continue
            seen.add(w)
            T=E.lift_x(w)
            if T in H or 4*T in H:continue
            B2=2*T
            C=B2[0]+e
            V=jets(A,B,P,M,vec,roots,h,U,c,T,R,e)
            assert V==prod(C-X for X in xs)
            D,A1,B1,X,Y=recover(A,B,C,R,e,V,M)
            assert D==2*sum(xs)
            xx,yy=velu(E,P,M,B2)
            assert X==xx and B2[1]*Y==yy
            assert A1==A-10*sum(3*z*z+A for z in xs)
            assert B1==B-14*sum(5*z**3+3*A*z+2*B for z in xs)
            assert yy**2==xx**3+A1*xx+B1
            checks+=1
            if checks==1:
                proj=table(A,B,P,R(T[0]),R(T[1]),M,vec,roots,h)
                for v,t in choices:
                    assert proj(v)==t*(2*T[1])**M*V.lift()[0]
                    err+=1
            if checks>=3:break
        if checks>=3:break
    assert checks
    # Test the first two nonzero multiples and their two-torsion shifts.
    cases=0
    for T in (P,2*P):
        for S0 in [E(0)]+[E(r,0) for r in roots]:
            Z=T+S0
            if Z==P or Z==-P:continue
            assert table(A,B,P,Z[0],Z[1],M,vec,roots,h)(U)==0
            cases+=1
    print("p",p,"M",M,"vector",vec,"common",gcd(M,p-1),"choices",err,"nonzero",nz,"jets",checks,"kernel",cases,flush=True)
    return err,nz,checks,cases


if __name__=='__main__':
    set_random_seed(18235)
    cases=[
       ((5,2,1,0,1,7),(1,1,1,2)),((11,1,7,1,3,5),(1,2)),
       ((19,0,5,1,5,9),(1,2,2)),((31,1,18,10,6,15),(1,1,2,3)),
       ((31,1,17,1,9,25),(3,4)),((37,1,15,2,5,27),(1,1,5)),
       ((29,1,7,0,6,7),(1,1,1,2)),((7,3,2,0,3,9),(1,2,2)),
       ((101,1,2,4,26,25),(3,4)),
       ((113,3,6,39,2,5),(1,2)),((41,0,1,7,4,7),(1,1,1,2)),
       ((31,2,25,0,5,37),(1,6)),((31,2,25,0,5,37),(1,2,4,4)),
       ((43,1,9,0,3,19),(1,3,3)),((53,1,1,0,1,29),(2,3,4)),
       ((59,2,25,0,5,61),(3,4,6)),((67,1,25,0,5,41),(4,5)),
       ((59,0,1,3,21,15),(1,1,2,3)),((41,0,1,1,17,21),(1,2,4)),
       ((23,1,12,5,2,15),(1,1,2,3))]
    counts=[run(*case) for case in cases]
    print("total",tuple(map(sum,zip(*counts))))
    print("PASS")
