"""Test the short products against the full Riemann--Roch basis on fixed data."""
from math import isqrt, prod, gcd
from itertools import combinations_with_replacement
from functools import lru_cache
from test_periodic_probes import add,sequence


def squares(k):
    for d in range(5):
        for row in combinations_with_replacement(range(1,isqrt(k)+1),d):
            if sum(x*x for x in row)==k-1:return (1,)+row
    raise AssertionError


def points(p,A,B):
    def find():
        for x in range(p):
            for y in range(1,p):
                if (y*y-x*x*x-A*x-B)%p:continue
                P=(x,y)
                H=[None,P]
                while True:
                    R=add(H[-1],P,A,p)
                    if R is None:break
                    H.append(R)
                if len(H)>p-12:return P,H
    return find()


def gauss(k,p,cols):
    # Rows of the echelon basis and the same operations on the original columns.
    basis = {}
    chosen = []
    for idx,(h,col) in enumerate(cols):
        r = col[:]
        co = [0]*k
        co[len(chosen)] = 1
        for j in range(k+1):
            if not r[j]:continue
            if j in basis:
                v,t = basis[j]
                a = r[j]
                r = [(x-a*y)%p for x,y in zip(r,v)]
                co = [(x-a*y)%p for x,y in zip(co,t)]
            else:
                inv = pow(r[j],-1,p)
                basis[j]=[x*inv%p for x in r],[x*inv%p for x in co]
                chosen.append(h)
                break
        if len(chosen)==k:return chosen,basis,idx+1
    raise AssertionError('rank too small')


def coordinates(col,basis,p,k):
    res = [0]*k
    for j,x in sorted(basis.items()):
        r,t = x
        a = col[j]
        res=[(q+a*u)%p for q,u in zip(res,t)]
        col=[(q-a*u)%p for q,u in zip(col,r)]
    assert not any(col)
    return res


def run(p,A,B):
    P,H=points(p,A,B)
    n=len(H)
    W=sequence(A,B,*P,p)
    @lru_cache(None)
    def XYZ(a):
        x=(P[0]*W(a)**2-W(a+1)*W(a-1))%p
        y=(W(a+2)*W(a-1)**2-W(a+1)**2*W(a-2))*pow(2*W(2),-1,p)%p
        return x,y,W(a)
    def shifts(k,m):
        side=k+2
        size=side**(len(m)-1)
        stride=0x9e3779b9
        while gcd(stride,side)!=1:stride+=1
        for index in range(size):
            raw=(index*stride+0x18b9ab)%size
            v=tuple((raw//(side**j))%side for j in range(len(m)-1))
            h=(-sum(a*b for a,b in zip(m[1:],v)),)+v
            assert sum(a*b for a,b in zip(m,h))==0
            yield h
    def powers(k):
        for b in (0,1):
            for a in range(1+(k-3*b)//2):
                yield a,b,k-2*a-3*b
    def rhs(i,v):
        x,y,s=XYZ(i)
        return pow(x,v[0],p)*pow(y,v[1],p)*pow(s,v[2],p)%p
    checked = poles = scanned = 0
    histogram=[0]*6
    for k in range(1,min(35,n//4-2)):
        assert n>4*(k+2) and k%p
        m=squares(k)
        histogram[len(m)]+=1
        @lru_cache(None)
        def left(i,h):
            return prod(W(i*a+b) for a,b in zip(m,h))%p
        rows=list(range(1,k+2))
        inv=[pow(W(i),-k,p) for i in rows]
        cols=((h,[left(i,h)*u%p for u,i in zip(inv,rows)]) for h in shifts(k,m))
        selected,echelon,cost=gauss(k,p,cols)
        scanned+=cost
        assert len(list(powers(k)))==k
        for v in powers(k):
            coeffs=coordinates([rhs(i,v)*u%p for u,i in zip(inv,rows)],echelon,p,k)
            for i in range(-n,n+1):
                val=sum(c*left(i,h) for c,h in zip(coeffs,selected))%p
                assert val==rhs(i,v),(i,k,m,v)
                checked+=1
                poles+=int(i%n==0)
    print("p",p,"order",n,"tested weights by factor count",histogram[1:],
          "candidate shifts",scanned,"comparisons",checked,"at O",poles)
    return checked,poles,histogram[5]


if __name__=='__main__':
    rows=[run(*r) for r in [(163,55,89),(113,73,111),(179,72,121)]]
    totals=list(map(sum,zip(*rows)))
    assert min(totals)>0
    print("total",totals[0],"at O",totals[1],"weights with five factors",totals[2])
    print("PASS")
