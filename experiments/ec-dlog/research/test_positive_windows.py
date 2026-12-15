"""Finite exact checks for the extrapolation and parity bounds in positive-windows.md."""
from fractions import Fraction as F
from itertools import product


def grid(L,k):
    out=[]
    x=1
    while (k+1)*x<=L:
        out.append(x)
        y=(k+1)*x//k+1
        x=y+(1-y%2)
    return out


def grid_test():
    lines=0
    for L in (32,67,100,500,4096,16384):
        for k in (1,2,3,5,8,13,21):
            G=grid(L,k)
            for j,x in enumerate(G):
                assert x%2==1 and x*(k+1)<=L
                assert (x+2*k)*k**j<=(1+2*k)*(k+1)**j
            assert G
            for a,b in product(G,repeat=2):
                assert -L<=(k+1)*a-k*b<=L
                assert (a+b)%2==0
                if a<b:
                    assert (k+1)*a-k*b<0
                    lines+=1
            j=len(G)
            assert ((1+2*k)*(k+1)**j-2*k*k**j)*(k+1)>L*k**j
    print('Separated odd pairs:',lines)


def val(a,b,c,t):
    return a*t*t+b*t+c


def quad_test():
    lines=good=equal=0
    for a,b,c in product(range(-9,10),repeat=3):
        x=val(a,b,c,0)
        y=val(a,b,c,1)
        h=val(a,b,c,F(1,2))
        for k in (1,2,3,5,8,13):
            z=val(a,b,c,-k)
            assert z==(k+1)*(2*k+1)*x+k*(2*k+1)*y-4*k*(k+1)*h
            lines+=1
            if h>=0 and min(x,y)>=0 and max(x,y)>0:
                mx=(2*k+1)**2*max(x,y)
                assert z<=mx
                good+=1
                equal+=z==mx
    assert equal>0
    print('Quadratic identities:',lines,'gap bounds:',good,'sharp:',equal)


def parity_test():
    # Metric scaled by 1/2. Only dyadic rational data and exact arithmetic.
    # The finite parity comparison is between a finite subset and a larger box.
    pts=list(product(range(-4,5),repeat=2))
    par=lambda x: (x[0]%2,x[1]%2)
    checked=classes=0
    for a,b,c in ((1,0,1),(7,5,4),(4,-5,7),(3,-1,2)):
        assert a*c>b*b
        def Q(x,y):
            return a*x*x+2*b*x*y+c*y*y
        for u,v in product(range(-5,6),repeat=2):
            def cost(p):
                return Q(3*p[0]-u,3*p[1]-v)
            best=min(map(cost,pts))
            for r in product(range(2),repeat=2):
                P=[p for p in pts if par(p)==r]
                s=min(P,key=cost)
                classes+=1
                for p in P:
                    h=tuple((x+y)//2 for x,y in zip(p,s))
                    d=tuple((x-y)//2 for x,y in zip(p,s))
                    assert cost(p)+cost(s)==2*cost(h)+18*Q(*d)
                    assert cost(p)>=best+9*Q(*d)
                    neg=tuple(-j for j in p)
                    assert cost(p)+cost(neg)==2*Q(u,v)+18*Q(*p)
                    checked+=1
    print('Parity cosets:',classes,'shifted norm checks:',checked)


def exact_test():
    # For any two inner test points, repeated extrapolation in at least one
    # direction finds a negative coordinate within the larger box.
    checked=0
    for d,L in ((1,96),(2,36),(3,18),(4,12)):
        pts=list(product(range(0,L//3+1,2),repeat=d))
        for x,y in product(pts,repeat=2):
            if x>=y:continue
            a,b=max(zip(x,y),key=lambda w:abs(w[0]-w[1]))
            if a>b:
                a,b=b,a
                x,y=y,x
            k=a//(b-a)+1
            z=[i+k*(i-j) for i,j in zip(x,y)]
            assert -L<=min(z)<0 and max(z)<=L
            checked+=1
    print('Exact extrapolations:',checked)


if __name__=='__main__':
    grid_test()
    quad_test()
    parity_test()
    exact_test()
    print('PASS')
