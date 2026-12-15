"""Two-reflection orbit checks, including collisions of different orbits."""
from collections import Counter
from test_centered_cone import direct,term,tri,sign,ceil


def run(b,H,depth):
    D=b*b-1
    F=direct(b,tri(H))
    seen=set()
    stats=Counter()
    for h in range((H+1)//2,H+1):
        Wmax=b*H//8
        for w in range(ceil(b-1-Wmax,2),(b-1+Wmax)//2+1):
            W=2*w-b+1
            assert abs(W)*8<=b*H
            key=tri(h),w
            assert key not in seen
            seen.add(key)
            weight=sign(1-h)
            sums=[0]*4
            visit=set()
            for side in (-1,1):
                i,j=(h if side>0 else 1-h),0
                prev=0
                for u in range(depth+1):
                    assert (i,j) not in visit
                    visit.add((i,j))
                    k=w-b*i
                    assert abs(k)*8>=b*H
                    assert term(b,w,i,j)==key[0]
                    X=D*(2*i-1)-b*W
                    Y=2*D*j-W
                    assert 2*side*X>=H*D
                    assert (2*k+1)*D==-b*X-W
                    assert (abs(Y)*4*b<=H*D if u==0 else X*Y>0)
                    M=max(abs(X),abs(Y))
                    assert M>=(2*b-1)*prev
                    prev=M
                    flags=[int(j>=0)-int(k<0)]
                    assert flags[0]==int(side<0 and u==0)
                    for delta in (-2,0,2):
                        flags.append(int(Y>=delta*D)-int(X>=-delta*D))
                    if u>=depth-1:assert not any(flags)
                    for m,z in enumerate(flags):
                        sums[m]+=sign(i+j)*z
                    if u%2==0:ii,jj=i,-1-2*w+2*b*i-j
                    else:ii,jj=1+2*b*j-i,j
                    assert sign(ii+jj)==-sign(i+j)
                    i,j=ii,jj
            assert sums==[weight]*4
            stats['points']+=len(visit)
            stats['orbits']+=1
            stats['other orbit contribution']+=int(F.get(key,0)!=weight)
            stats['complete cancellation']+=int(key not in F)
    return stats


if __name__=='__main__':
    total=Counter()
    for b,H in [(8,8),(9,10),(10,12),(13,9),(16,16),(19,14),(31,18),(37,12)]:
        c=run(b,H,10)
        print("b",b,"H",H,dict(sorted(c.items())))
        total.update(c)
    assert total['complete cancellation']>0
    print('all',dict(sorted(total.items())))
    print('PASS')
