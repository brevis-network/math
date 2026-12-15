"""Finite checks on small integer lattices and quotients, independent of curves."""
from collections import defaultdict
from itertools import product
from fractions import Fraction as Q
from math import prod


def tri_solve(M,x):
    u=[Q(0)]*len(M)
    for j in reversed(range(len(M))):
        u[j]=(Q(x[j])-sum(M[j][i]*u[i] for i in range(j+1,len(M))))/M[j][j]
    return tuple(u)


def upper(M):
    s=len(M)
    delta=prod(M[i][i] for i in range(s))
    E=[tuple(int(j==i) for i in range(s)) for j in range(s)]
    V=[tri_solve(M,col) for col in E]
    assert all(x.denominator>0 and delta%x.denominator==0 and abs(x)<=2**s for w in V for x in w)
    C=[[int(delta*V[i][j]) for i in range(s)] for j in range(s)]
    count=0
    for w in product(range(-2,3),repeat=s):
        y=[sum(a*b for a,b in zip(c,w)) for c in C]
        assert [Q(t,delta) for t in y]==list(tri_solve(M,w))
        bound=1+2*s*2**s
        assert all(abs(t//delta)<=bound for t in y)
        separates=any(1<=t-delta*(t//delta)<delta for t in y)
        assert separates==any(a.denominator>1 for a in tri_solve(M,w))
        count+=int(separates)
    print('dimension=%d index=%d outside=%d'%(s,delta,count))


def minimal(n,coefs,s):
    a=len(coefs)
    N=2**a
    # Every tested affine slice is convex.
    classes=defaultdict(list)
    for z in product(range(-s,s+1),repeat=a):
        r=sum(x*x for x in z)
        if r>s*s:continue
        value=sum(x*y for x,y in zip(z,coefs))%n
        for c in range(4):
            if sum(z[j]*(1+c*j) for j in range(a))>=c:
                classes[c,value].append((r,z))
    repeated=cancel=0
    mx=0
    for (c,value),row in sorted(classes.items()):
        r=min(row)[0]
        shortest=[z for h,z in row if h==r]
        assert len(shortest)<=N
        mx=max(mx,len(shortest))
        repeated+=len({tuple(i%2 for i in z) for z in shortest})<len(shortest)
        cancel+=len(shortest)%2==0
        for z in shortest:
            for w in shortest:
                if z!=w and all((x+y)%2==0 for x,y in zip(z,w)):
                    # A common coordinate parity need not put the midpoint in the fiber.
                    mid=tuple((x+y)//2 for x,y in zip(z,w))
                    assert sum(x*y for x,y in zip(mid,coefs))%n!=value
        p=104729
        assert p>2*s+N*N*(a+1)
        for t in range(p):
            bins=defaultdict(list)
            for z in shortest:bins[sum(x*t**j for j,x in enumerate(z))%p].append(z)
            if len(bins)==len(shortest):break
        else:raise AssertionError
        for bucket in bins.values():
            assert len(bucket)%2==1
            recovered=tuple(next(u for u in range(-s,s+1) if sum(z[j]==u for z in bucket)%2) for j in range(a))
            assert recovered in bucket
    print('mod=%d dimension=%d slices=%d max_minimizers=%d parity_failures=%d even_counts=%d'%
          (n,a,len(classes),mx,repeated,cancel))
    return repeated,cancel


def quotient(M,P):
    # Fixed lookup table in Z/M0 x Z/M1. Check every residue against a direct linear test.
    N=prod(M)
    all_g=list(product(*(range(r) for r in M)))
    checked=0
    for K in ((1,1),(2,1),(1,3),(2,3)):
        if any(r%k for r,k in zip(M,K)):continue
        order=next(z for z in range(1,N+1) if all(z*x%k==0 for x,k in zip(P,K)))
        for target in all_g:
            true=[x for x in range(N) if all((x*u-v)%r==0 for r,u,v in zip(M,P,target))]
            residues=[a for a in range(order) if all((v-a*u)%k==0 for u,v,k in zip(P,target,K))]
            assert len(residues)<=1
            out=[]
            if residues:
                a=residues[0]
                v=[(order*z)//k for z,k in zip(P,K)]
                w=[(y-a*z)//k for y,z,k in zip(target,P,K)]
                out=[a+order*j for j in range(N//order) if
                     all((j*x-y)%(r//k)==0 for x,y,r,k in zip(v,w,M,K))]
            assert true==out
            checked+=1
    return checked


if __name__=='__main__':
    for M in (((3,1),(0,4)),((2,1,-1),(0,5,3),(0,0,1)),
              ((3,1,2,2),(0,4,1,-2),(0,0,7,-5),(0,0,0,2)),
              ((5,-4,4,-3,2),(0,3,-2,-2,2),(0,0,4,1,2),(0,0,0,2,-1),(0,0,0,0,1))):
        upper(M)
    fail=0
    for n,w in ((4,(0,1)),(8,(1,2,4)),(24,(2,3,6)),(36,(1,2,3,9)),(37,(2,4,5,6))):
        x,y=minimal(n,w,5)
        fail+=x
    assert fail
    count=sum(quotient((6,9),P) for P in ((0,0),(0,2),(1,3),(2,7),(3,4)))
    print('Cofactor decompositions and target checks:',count)
    print('PASS')
