"""Independent division, centered signed cones and their two reflections.

All coefficients are integers. A state is stored with twice the angular
coordinates, so the two zero walls can also be tested without rounding.
"""
from collections import Counter
from math import isqrt


def sign(i):
    return 1-2*(i&1)


def tri(i):
    return i*(i-1)//2


def direct(b,K):
    """Divide theta(Z^b) by theta(Z) over Laurent polynomials in Z."""
    T=[(tri(i),i,sign(i)) for i in range(-K-2,K+3) if tri(i)<=K]
    H=[]
    for e in range(K+1):
        rhs=Counter()
        for j,l,c in T:
            if e==j:
                rhs[b*l]+=c
            if 0<j<=e:
                for w,a in H[e-j].items():
                    rhs[w+l]-=c*a
        rhs={u:c for u,c in rhs.items() if c}
        h={}
        v=0
        if rhs:
            for w in range(min(rhs),max(rhs)+1):
                v+=rhs.get(w,0)
                if v:h[w]=v
        assert v==0
        H.append(h)
    # theta'(1) = -Lambda
    result=Counter()
    for j,l,c in T:
        if l:
            for e,row in enumerate(H[:K+1-j]):
                for w,a in row.items():
                    result[e+j,w]-=l*c*a
    return {u:c for u,c in result.items() if c}


def term(b,w,i,j):
    k=w-b*i
    return tri(i)+tri(j+1)+j*k


def ceil(n,d):
    return -((-n)//d)


def cone(b,K,cut=0):
    D=b*b-1
    Wmax=isqrt(D*(8*K+1))
    # Tests also use other centers that can give a few negative powers.
    if cut:Wmax+=10*D
    ans=Counter()
    counts=Counter()
    for w in range(ceil(b-1-Wmax,2),(b-1+Wmax)//2+1):
        W=2*w-b+1
        # The standard center. X=2D*x,Y=2D*y.
        R=isqrt(D*D*(8*K+1)-D*W*W) if not cut else 4*D*(b+K+5)
        lo=ceil(D+b*W-R,2*D)
        hi=(D+b*W+R)//(2*D)
        for i in range(lo,hi+1):
            X=D*(2*i-1)-b*W
            if not cut:
                bound=D*D*(8*K+1)-D*W*W-X*X
                if bound<0:continue
                # |Y|^2+2b|X||Y|<=bound
                R2=isqrt(b*b*X*X+bound)-b*abs(X)
            else:R2=R
            for j in range(ceil(W-R2,2*D),(W+R2)//(2*D)+1):
                Y=D*2*j-W
                # Exact tie convention in both halves.
                val=int(Y>=cut*D)-int(X>=-cut*D)
                if not val:continue
                e=term(b,w,i,j)
                if e>K:continue
                ii=1+2*b*j-i
                jj=-1-2*w+2*b*i-j
                assert term(b,w,ii,j)==e==term(b,w,i,jj)
                assert sign(i)==-sign(ii) and sign(j)==-sign(jj)
                assert (8*e+1)*D*D==D*W*W+X*X+Y*Y-2*b*X*Y
                if not cut:
                    assert e>=0 and X*Y<=0
                    assert abs(W)<=Wmax
                    assert term(b,w+D,i+b,j+1)==e+(W+D)//2
                    assert sign(i+b+j+1)==sign(i+j)*sign(b+1)
                ans[e,w]+=val*sign(i+j)
                counts['terms']+=1
                counts['xwall']+=int(not X)
                counts['ywall']+=int(not Y)
                counts['negative']+=int(e<0)
    return {u:c for u,c in ans.items() if c},counts


def run():
    stats=Counter()
    for K,values in [(20,range(2,11)),(79,range(2,31)),(160,[13,19,31,49])]:
        groups=Counter()
        for b in values:
            H=direct(b,K)
            F,c=cone(b,K)
            assert F==H,(b,K,len(F),len(H))
            groups.update(c)
            groups['nonzero']+=len(H)
            groups['cases']+=1
            if K==20 and b<8:
                for u in (-1,1):
                    alt,d=cone(b,K,u)
                    assert alt==H
                    groups['shifted']+=1
                    groups['negative shifted terms']+=d['negative']
        print("precision",K,dict(sorted(groups.items())))
        stats.update(groups)
    print("all",dict(sorted(stats.items())))
    assert stats['xwall'] and stats['ywall'] and stats['negative shifted terms']
    print("PASS")


if __name__=='__main__':run()
