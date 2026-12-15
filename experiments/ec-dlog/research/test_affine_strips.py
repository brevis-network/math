"""Finite checks for affine-strips.md. Uses exact rational endpoints and prime fields."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, floor, gcd


def choose(x, i):
    return comb(x,i) if x>=0 else (-1)**i * comb(i-1-x,i)


def endpoint(k,A,B,C,h):
    g=gcd(A,B)
    if (k-C)%g:
        return None
    step=A//g
    y0=((k-C)//g)*pow(B//g,-1,step)%step
    y=y0+step*floor((h(k)-y0)/step)
    x=(k-C-B*y)//A
    assert A*x+B*y+C==k and y<=h(k)<y+step
    return x,y


def nonempty(k,A,B,C,f1,f2):
    out=[]
    for y in range(floor(min(f1(k),f2(k)))+1,floor(max(f1(k),f2(k)))+1):
        if (k-B*y-C)%A==0:
            out.append(((k-B*y-C)//A,y,1 if f1(k)>f2(k) else -1))
    return out


def make_shift(A,B,a,T):
    v=round(2*T*a)
    u=round(Q(2*T-B*v,A))
    s=A*u+B*v
    return s,u,v


def pointwise():
    checks=flips=empty=resonant=0
    for A,B,C in ((5,-3,-2),(6,4,1),(4,0,2),(7,7,6),(8,-2,1)):
        for (a,b),(c,d) in product(((Q(1,7),Q(2,7)),(Q(-1,5),Q(11,4)),
                                     (Q(0),Q(-2)),(Q(0),Q(1))),repeat=2):
            f1=lambda k:a*k+b
            f2=lambda k:c*k+d
            for k in range(-24,25):
                u=endpoint(k,A,B,C,f1)
                v=endpoint(k,A,B,C,f2)
                grid=nonempty(k,A,B,C,f1,f2)
                empty+=not bool(grid)
                flips+=bool(grid) and grid[0][-1]<0
                for p,al,be in ((2,1,1),(3,2,1),(5,2,3),(7,3,5),(11,2,7)):
                    g=gcd(A,B)
                    J=pow(al,-B//g,p)*pow(be,A//g,p)%p
                    def mono(pt):
                        if pt is None: return 0
                        return pow(al,pt[0],p)*pow(be,pt[1],p)%p
                    F=sum(sig*mono((x,y)) for x,y,sig in grid)%p
                    assert ((1-pow(J,-1,p))*F-mono(u)+mono(v))%p==0
                    resonant+=J==1 and bool(grid)
                    checks+=1
                if grid:
                    W=max(max(abs(x),abs(y),1) for x,y,sig in grid)
                    assert abs(f1(k))<=W+A and abs(f2(k))<=W+A
    print(f'Endpoint identities: {checks}, resonant nonempty {resonant}, empty strips {empty}, reversed {flips}')


def exceptional():
    checked=bad_count=0
    for A,B,C,R in ((167,-95,-19,96),(132,24,5,80),(155,155,53,132),
                    (197,0,0,108),(163,-2,-8,108)):
        T=2*A+37
        for a,b in product((Q(-1,R),Q(-2,3*R),Q(0),Q(3,7*R),Q(1,R)),
                           (Q(19,3),Q(-2),Q(-3,13))):
            s,u,v=make_shift(A,B,a,T)
            f=lambda k:a*k+b
            assert T<=s<=3*T and abs(a*s-v)<=Q(A,R)
            for lo in (-3*T,-137,0,91):
                admissible=set()
                bad=set()
                for k in range(lo,lo+T):
                    e=endpoint(k,A,B,C,f)
                    old=endpoint(k-s,A,B,C,f)
                    if e is not None and (old[0]+u,old[1]+v)!=e:
                        bad.add(k)
                    for y in range(floor(f(k)-Q(A,R)),floor(f(k)+Q(A,R))+1):
                        if (k-B*y-C)%A==0 and abs(y-f(k))<=Q(A,R):
                            admissible.add(k)
                assert bad<=admissible
                assert len(admissible)*R<=8*T
                bad_count+=len(bad)
                checked+=1
    print(f'Affine shifts: {checked} intervals, {bad_count} actual exceptions covered')


def dissipate():
    # A direct application of both scalar difference operators; includes
    # p-adic resonances, negative powers and degrees above the characteristic.
    test=holes=zero=0
    for A,B,C in ((23,11,-4),(19,-8,5),(18,3,2),(17,0,-2)):
        T=27
        modes=((Q(1,19),Q(89,2)),(Q(-1,17),Q(-63,2)))
        functions=[lambda k,a=a,b=b:a*k+b for a,b in modes]
        shifts=[make_shift(A,B,a,T) for a,b in modes]
        for i,l in ((0,0),(1,0),(0,1),(2,1),(1,3)):
            D=i+l
            for p,al,be in ((2,1,1),(3,2,1),(5,2,3),(7,3,5),(13,1,1)):
                coeff=Counter({0:1})
                for s,u,v in shifts:
                    for _ in range(D+1):
                        c=pow(al,u,p)*pow(be,v,p)%p
                        nxt=coeff.copy()
                        for k,wt in coeff.items():
                            nxt[k+s]=(nxt[k+s]-wt*c)%p
                        coeff=nxt
                cells={h*shifts[0][0]+j*shifts[1][0] for h,j in product(range(D+2),repeat=2)}
                assert set(coeff)<=cells and len(cells)<=(D+2)**2 and coeff[0]==1
                assert sum(coeff[d]*(0<=T-1-d) for d in coeff)==1
                cache={}
                for k in range(T):
                    lucky=True
                    for f,(s,u,v) in zip(functions,shifts):
                        for cell in cells:
                            a=endpoint(k-cell,A,B,C,f)
                            b=endpoint(k-cell-s,A,B,C,f)
                            if a is not None and (b[0]+u,b[1]+v)!=a:
                                lucky=False
                    if not lucky:
                        holes+=1
                        continue
                    for h in coeff:
                        if k-h not in cache:
                            cache[k-h]=sum(sig*pow(al,x,p)*pow(be,y,p)*choose(x,i)*choose(y,l)
                                         for x,y,sig in nonempty(k-h,A,B,C,*functions))%p
                    assert sum(t*cache[k-h] for h,t in coeff.items())%p==0
                    zero+=not any(cache[k-h] for h in coeff)
                    test+=1
    print(f'Scalar filters on binomial weights: {test} clean starts ({zero} all zero), {holes} excluded')


if __name__=='__main__':
    pointwise()
    exceptional()
    dissipate()
