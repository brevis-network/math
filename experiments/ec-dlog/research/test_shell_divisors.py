"""Residue reindexing, cusp separation, and an actual chain of kernels."""
from math import gcd,isqrt
from test_shell_geometry import degree,short
from functools import lru_cache
from sage.all import GF, PolynomialRing, matrix, prod, set_random_seed
from itertools import combinations_with_replacement


def root(l,v):
    b=1
    a=0
    for _ in range(v):
        a=next(a+b*j for j in range(l) if ((a+b*j)**2+1)%(b*l)==0)
        b*=l
    assert gcd(a,b)==1
    return a,b


def gaussian_generator(A,B):
    r=isqrt(B)
    for x in range(1,r+1):
        for y in [isqrt(B-x*x),-isqrt(B-x*x)]:
            if x*x+y*y==B and (x+A*y)%B==0:
                assert gcd(x,B)==gcd(y,B)==1 and (y-A*x)%B==0
                return x,y
    raise ValueError((A,B))


def verify_label(A,B,M):
    a,b=gaussian_generator(A,B)
    orig=[{} for _ in range(B)]
    def pairs(L):
        for r in range(-isqrt(L),isqrt(L)+1):
            m=isqrt(L-r*r)
            for s in range(-m,m+1):
                yield r,s
    for r,s in pairs(M):
        u,v=a*r+b*s,b*r-a*s
        j=r*r+s*s
        z=(r+A*s)%B
        assert u%B==(a*z)%B and v%B==A*u%B and u*u+v*v==j*B
        orig[z][j]=orig[z].get(j,0)+1
    num=0
    for u,v in pairs(B*M):
        if (v-A*u)%B:continue
        z=pow(a,-1,B)*u%B
        assert (u*u+v*v)%B==0
        h=(u*u+v*v)//B
        orig[z][h]-=1
        num+=1
    assert all(not any(f.values()) for f in orig)
    return num


def labels(A,B):
    s,t=gaussian_generator(A,B)
    # n[z] is the smallest odd norm in the class attached to 2z.
    n=[]
    for z in range(B):
        x=2*short(z,B)
        y=2*short(A*z,B)
        x+=B if x<=0 else -B
        y+=B if y<=0 else -B
        assert x%2 and y%2
        a=x*(s-t)+y*(s+t)
        b=y*(s-t)-x*(s+t)
        assert a%(2*B)==b%(2*B)==0
        a//=2*B
        b//=2*B
        assert a*a+b*b==(x*x+y*y)//(2*B)
        assert (a*a+b*b)%4==1
        n.append(a*a+b*b)
    assert n[0]==B
    for u in [1,-1,A,-A]:
        assert all(n[u*z%B]==v for z,v in enumerate(n))
    return n


def separate(A,B):
    n=labels(A,B)
    U=[x for x in range(1,B) if gcd(x,B)==1 and x==min(x,B-x,A*x%B,-A*x%B)]
    z0=n.index(1)
    # Greedily increase the least order among the competing unit cusps.
    R=(B-1)//4
    scores=[0]*len(U)
    choices=[]
    assert U[0]==1
    table=[(z,[(n[z*u%B]-1)//4 for u in U]) for z,m in enumerate(n)
           if m*80<=B+80 and z==min(z,B-z,A*z%B,-A*z%B)]
    for _ in range(12):
        z,inc=max(table,key=lambda rec:sorted(x+y-rec[1][0] for x,y in zip(scores[1:],rec[1][1:])))
        scores=[a+b for a,b in zip(scores,inc)]
        choices.append(z)
        if min(scores[1:])-scores[0]>=max(1,B//12):break
    width=min(R,min(scores[1:]))-scores[0]
    assert width>0
    # Check the four adjustments by independent sumsets of actual orders.
    spectrum={(x-1)//4 for x in n}
    double={x+y for x in spectrum for y in spectrum}
    assert all(any(j-i in double for i in double) for j in range(width))
    for u in U:
        assert sum((n[u*z%B]-1)//4 for z in choices)==scores[U.index(u)]
        assert n[z0*u%B]==1 or u!=1
    assert len(U)*width<=degree(B)
    return len(U),choices,scores[0],width,len(U)*width


def rows(A,B,M,k):
    T=PolynomialRing(k,'t')
    f=[{} for _ in range(B)]
    for x in range(-isqrt(M),isqrt(M)+1):
        q=isqrt(M-x*x)
        for y in range(-q,q+1):
            j=x*x+y*y
            z=(x+A*y)%B
            f[z][j]=f[z].get(j,0)+1
    return [T(r) for r in f]


def profile(V,m,h,k):
    w=list(dict.fromkeys(V))
    z=matrix(k,[prod(a).truncate(m+1).padded_list(m+1)+[1] for a in combinations_with_replacement(w,h)])
    piv=z.pivots()
    assert m+1 not in piv
    a=z.matrix_from_columns(piv).solve_right(z.column(m+1))
    c=max(i for i,x in zip(piv,a) if x)
    return set(piv),set(piv)-{c},c


def compare(l,v,p,h):
    A,B=root(l,v)
    k=GF(p)
    M=h*degree(B)
    Z=rows(A,B,M,k)
    last=set()
    sizes=[]
    for s in range(1,v+1):
        b=l**s
        V=rows(A,b,M,k)
        assert V==[sum(Z[i::b]) for i in range(b)]
        U,N,c=profile(V,h*degree(b),h,k)
        assert last<=N
        sizes.append((b,len(U),c))
        last=N
    return sizes


def run():
    set_random_seed(17303)
    num=0
    for l,v in [(5,1),(5,2),(5,3),(5,4),(13,1),(13,2),(17,1),(17,2)]:
        A,B=root(l,v)
        num+=verify_label(A,B,125)
        print("l",l,"v",v,"root, modulus, degree",A,B,degree(B))
    print('unary pairs',num)
    for l,v in [(5,3),(5,4),(5,5),(13,2),(13,3),(17,2),(29,2)]:
        A,B=root(l,v)
        print("B",B,"unit orbits, labels, start, width, rank",separate(A,B))
    for p in [3,7,6569]:
        for j in [1,2,3,4,5]:
            print("p",p,"h",j,"B, rank, cutoff",compare(5,2,p,j))
    print('PASS')


if __name__=='__main__':run()
