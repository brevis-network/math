"""Small tests of the projective orbit construction. No logarithm routine."""
from math import lcm
from sage.all import GF, EllipticCurve, set_random_seed


def check(p,m,r,mode,twist):
    k=p**r
    q=p**m
    d=k+1
    n=lcm(m*(p if mode=='translate' else 2),r)
    F=GF(p**n,name='x')
    g=F.multiplicative_generator()
    b=g**((p**n-1)//(q-1))
    c=g**((p**n-1)//(k-1))
    C=[F.zero()]+[c**j for j in range(k-1)]
    assert len(set(C))==k
    if mode=='translate':
        y=g**((p**n-1)//(q**p-1))
        base=y
        for j in range(1,p+1):
            y=base**j
            z=sum(y**(q**i) for i in range(p))
            if z:break
        else:raise AssertionError('no nonzero trace')
        T=-sum(i*y**(q**i) for i in range(p))/z
        assert T**q==T+1
    elif mode=='reciprocal':
        T=g**((p**n-1)//(q+1))
        assert T**q==1/T
    else:
        assert mode=='negative'
        T=g**((p**n-1)//(2*(q-1)))
        assert T**q==-T
    G=1+(T**k-T)**(k-1)
    assert G and T**k!=T
    for j in range(twist and 1 or 2,q-1,2):
        delta=b**j
        A=1/delta-1
        B=A**(p**((-r)%m))/G
        lam=B*(B**k-A)/(1+A)
        if lam!=1:break
    else:raise AssertionError('change the toy example')
    assert lam**q==lam and lam!=0
    assert (delta**((q-1)//2)==-1)==twist
    E=EllipticCurve(F,[0,delta*(1+lam),0,delta**2*lam,0])
    labels=C+[None]
    U=T**k
    roots=[B*(U+i)**(k-1) for i in C]+[B]
    assert len(set(roots))==d
    idx={x:i for i,x in enumerate(roots)}
    pts=[]
    for x in roots:
        assert x**d-A*x==(1+A)*lam
        assert delta*x*(1+x)**k==x+lam
        pts.append(E(delta*x,delta**2*x*(x+1)**(d//2)))
    perm=[idx[x**q] for x in roots]
    assert sorted(perm)==list(range(d))
    # Cross ratios relative to three fixed labels.
    def cr(i,j,l,m):
        def w(u,v):
            if u is None:return F.one()
            if v is None:return -F.one()
            return u-v
        return w(i,l)*w(j,m)/(w(i,m)*w(j,l))
    images=[labels[i] for i in perm]
    for j in range(2,d-1):
        assert cr(labels[0],labels[1],labels[-1],labels[j])**q == cr(images[0],images[1],images[-1],images[j])
    used=set()
    order=1
    o=0
    for j in range(d):
        if j in used:continue
        i=j
        s=E(0)
        h=0
        while i not in used:
            used.add(i)
            s+=pts[i]
            h+=1
            i=perm[i]
        assert i==j
        assert s.is_zero() or (s[0]**q==s[0] and s[1]**q==s[1])
        o+=1
        order=lcm(order,h)
    assert order<=r*(p+1)
    assert any((r*a)%order==0 for a in (p-1,p,p+1))
    print('p=%d m=%d r=%d %s twist=%d roots=%d period=%d orbits=%d'%(p,m,r,mode,int(twist),d,order,o))


if __name__=='__main__':
    set_random_seed(334)
    for row in ((7,1,3,'translate'),(5,2,3,'translate'),(5,4,3,'negative'),
                (5,4,3,'reciprocal'),(7,2,3,'negative'),(7,4,3,'reciprocal')):
        for t in (False,True):
            check(*row,t)
    print('PASS')
