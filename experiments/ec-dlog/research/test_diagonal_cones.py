"""Common-degree diagonal obstruction checked by integral convolution."""
from collections import Counter
from test_triangular_slices import exceptional,tri,sign,ceil
from test_common_energy import cones,lift


def power(F,d,K,p):
    a={0:1}
    terms=0
    for _ in range(d):
        b=Counter()
        for e,x in a.items():
            for k,y in F.items():
                if k>K-e:continue
                terms+=1
                b[e+k]+=x*y
        a={e:t%(p*p) for e,t in b.items() if t%(p*p)}
    return a.get(K,0),terms


def run():
    count=updates=0
    for p,d in [(2,4),(5,5),(7,7),(2,8),(3,9),(5,25)]:
        changed=ncases=0
        for b in [8,9,12,16]:
            h=b
            R=b*h//8

            omitted=exceptional(b,h)
            candidates=[i for i in range(ceil(b-1-R,2),(b-1+R)//2+1) if i not in omitted]
            assert candidates
            for w in sorted({candidates[i] for i in [0,len(candidates)//2,-1]}):
                K=d*tri(h)
                full=Counter()
                short=Counter()
                for e,k,i,j,a in cones(b,w,K):
                    full[e]+=a
                    if 8*abs(k)<b*h:
                        short[e]+=a
                assert full[tri(h)]==sign(1-h) and not short[tri(h)]
                c,u=power(full,d,K,p)
                t,v=power(short,d,K,p)
                assert (c-sign(1-h))%p==t%p==0
                assert c!=t
                changed+=int((c-sign(1-h)**d)%(p*p)!=0)
                lift([b]*d,[w]*d,K)
                updates+=u+v
                ncases+=1
        count+=ncases
        print("p",p,"d",d,"nonzero diagonals",ncases,"differs from diagonal mod p^2",changed)
    print("total",count,"nonzero, updates",updates)
    print('PASS')


if __name__=='__main__':run()
