"""Small tests of geometric edge weights and the relative trace split in scaled-covers.md."""
from collections import Counter,defaultdict
from itertools import product,combinations
from math import comb
from sage.all import GF, matrix, vector, prod, PolynomialRing, set_random_seed
from test_hankel_covers import multiply


def trace(x,s,q):
    y=x
    a=s
    while a<q:
        y+=x**a
        a*=s
    assert y**s==y
    return y


def direct(k,D,tables):
    left={(a,j) for a,d in enumerate(D) for j in range(d)}
    edges={v:[] for v in left}
    for S,mu,scale in tables:
        for vals in product(*(range(D[a]) for a in S)):
            edge=set(zip(S,vals))
            w=mu[sum(vals)]*prod(g**j for g,j in zip(scale,vals))
            if w:
                for v in edge:edges[v].append((edge,w))
    def rec(vertices):
        if not vertices: return k.one()
        return sum((w*rec(vertices-e) for e,w in edges[min(vertices)] if e<=vertices),k.zero())
    return rec(left)


def orbits(k,s):
    ratios=[x for x in k if x and x**s==x]
    assert len(ratios)==s-1
    seen=set()
    reps=[]
    for x in k:
        if x and x not in seen:
            seen.update(x*b for b in ratios)
            reps.append(x)
    assert len(seen)==int(k.cardinality())-1
    return ratios,reps


def check_coverage(k,s,D,sets,n,st):
    ratios,reps=orbits(k,s)
    width=1+max(sum(D[a]-1 for a in S) for S in sets)
    labels=[x for x in k if x][:width]
    inv=matrix(k,[[x**i for x in labels] for i in range(width)]).inverse()
    val=list(k)
    one,z=k.one(),k.zero()
    systems=[]
    slots=[{0:one} for rep in reps]
    destinations={x*b:(i,a) for i,x in enumerate(reps) for a,b in enumerate(ratios)}
    for i,S in enumerate(sets):
        scale=[ratios[(1+n+2*i+i*j+j*j)%len(ratios)] for j in range(len(S))]
        mu=[val[(t*t+(i+3)*t+2*n+1+i)%len(val)] for t in range(width)]
        systems.append((S,mu,scale))
        lambdas=inv*vector(k,mu)
        for x,w in zip(labels,lambdas):
            j=destinations[x][0]
            mask=0
            for a,b in zip(S,scale):
                h,v=destinations[b*x]
                assert h==j
                mask|=1<<(a*len(ratios)+v)
            slots[j]=multiply(slots[j],{0:one,mask:w},z)
    def rec(i,old,w):
        if i==len(reps):
            if all(len(row)==d for row,d in zip(old,D)):
                st['leaf']+=1
                return w
            return z
        ans=z
        for mask,fac in slots[i].items():
            new=[list(row) for row in old]
            wt=w*fac
            bad=False
            for a in range(len(D)):
                for b,y in enumerate(ratios):
                    if mask&(1<<(a*len(ratios)+b)):
                        if len(new[a])>=D[a]:
                            bad=True
                            break
                        x=reps[i]*y
                        wt*=prod([x-x0 for x0 in new[a]],one)
                        new[a].append(x)
                if bad:break
            if not bad:ans+=rec(i+1,new,wt)
        return ans
    got=rec(0,[[] for a in D],one)
    assert got==direct(k,D,systems)
    st['systems']+=1
    st['nonzero']+=bool(got)


def check_split(k,s,st):
    q=int(k.cardinality())
    ratios,reps=orbits(k,s)
    z=PolynomialRing(k,'z').gen()
    w=z
    powers=[]
    e=1
    while e<q:
        powers.append(e)
        e*=s
    def defm(a):
        return sum(a**h*z**(h-1) for h in powers)
    num=0
    for t in k:
        b=[trace(t*x,s,q) for x in reps]
        if 4*b.count(k.zero())>3*len(b):continue
        num+=1
        norm={x:x/h for x,h in zip(reps,b) if h}
        assert len(set(norm.values()))==len(norm)
        if len(norm)<len(reps):st['zero']+=1
        st['nodes']+=1
        if num>7: continue
        for n in range(2):
            used=[(x,a,b[i]) for i,x in enumerate(reps) for j,a in enumerate(ratios)
                  if (i*5+j*3+n)%7<3][:8]
            m=len(used)
            if m<2:continue
            pts=[x*a for x,a,y in used]
            E=comb(m,2)
            v=(2*E-(s-1)*m)//(2*s)
            raw=prod(defm(x)-defm(y) for x,y in combinations(pts,2))
            common=1-z**(q-1)
            if v<0:
                F=raw*common**(-v)
            else:
                F,rem=raw.quo_rem(common**v)
                assert not rem
            assert F.degree()<=q*(m+1)
            assert F(0)==prod(x-y for x,y in combinations(pts,2))
            C=defaultdict(list)
            for x,a,y in used:
                C[a*y].append(a*x)
            Et=sum(comb(len(vs),2) for vs in C.values())
            assert Et>=v
            within=prod([x-y for vs in C.values() for x,y in combinations(vs,2)],k.one())
            normalized=prod([x-y for x,y in combinations(C[k.zero()],2)],k.one())
            for b0 in ratios:
                ys=[norm[x] for x,a,y in used if a*y==b0]
                assert sorted(map(str,ys))==sorted(str(x/b0) for x in C[b0])
                normalized*=b0**comb(len(ys),2)*prod([x-y for x,y in combinations(ys,2)],k.one())
            assert within==normalized
            corr=w.parent().one()
            for x,y in combinations(pts,2):
                delta=trace(t*(x-y),s,q)
                if delta:
                    corr*=delta+sum((x-y)**h*w**h for h in powers)
                else:
                    corr*=sum((x-y)**(h-1)*w**(h-1) for h in powers)
            assert raw(t+w)*(t+w)**E==w**Et*normalized*corr
            st['splits']+=1
            st['common']+=int(v>0)
    assert num*3>=q


def check_glue(k,st):
    J=matrix(k,[[0,1],[1,0]])
    for a in k:
        P=matrix(k,[[1,0],[a,1]])
        assert J*(P*J)==J*(J*P.transpose())==P.transpose()
        for K in (P*J,J*P.transpose(),J):
            M=J*K
            # Explicit x_0,x_1,y_0,y_1,z_0,z_1 in a square-zero algebra.
            f={0:k.one()}
            for i in range(2):
                f=multiply(f,{0:k.one(),(1<<i)|(1<<(3-i)):k.one()},k.zero())
                for j in range(2):
                    f=multiply(f,{0:k.one(),(1<<(i+2))|(1<<(j+4)):K[i,j]},k.zero())
            for mon in range(4):
                g=multiply(f,{mon:k.one()},k.zero())
                got={b-15:c for b,c in g.items() if b&15==15}
                expected={0:k.one()}
                for i in range(2):
                    if mon&(1<<i):
                        expected=multiply(expected,{1<<(4+j):M[i,j] for j in range(2)},k.zero())
                assert got==expected
                st['glue']+=1


def main():
    set_random_seed(414101)
    st=Counter()
    check_glue(GF(8,name='g'),st)
    for q,s in [(16,4),(64,4),(64,8)]:
        k=GF(q,name='a')
        for n in range(3):
            for D,sets in [((2,2),[(0,1),(0,1)]),
                           ((2,2,2),[(0,1),(1,2),(0,2),(0,1,2)]),
                           ((3,2,1),[(0,1),(1,2),(0,2),(0,1,2)])]:
                check_coverage(k,s,D,sets,n,st)
        check_split(k,s,st)
    print('Cover systems={systems}, nonzero={nonzero}, joint Vandermonde leaves={leaf}.'.format(**st))
    print('Relative trace nodes={nodes}, with a zero orbit={zero}, normalized products={splits}, positive common orders={common}.'.format(**st))
    print('Two-class substitutions={glue}.'.format(**st))
    print('PASS')


if __name__=='__main__':main()
