"""Independent finite identities used in short-intervals.md, without any ECDLP."""
from itertools import combinations
from math import isqrt
from fractions import Fraction as F
from mpmath import mp

mp.dps = 75


def pset(m):
    return [p for p in range(2,m+1) if all(p%r for r in range(2,isqrt(p)+1))]


def params():
    for j in range(91):
        a=F(3,7)+F(j,1260)
        s=1-a
        w=1-a/3
        assert a+s==1 and 3*w==2+s
        assert 2*w>1+a and w>a
        assert w/2-a==F(1,2)-7*a/6<=0
        assert (2-w)/2-(1-a)==-(w/2-a)
        for rho in (F(9,16),F(5,8),F(2,3),F(3,4),F(1)):
            th=(F(1,2)+rho)/2
            assert F(1,2)<th<rho
            b=1+int((1+th)/(2*th-1))
            assert th-2*b*(th-F(1,2)) < -1
    print('Checked 455 exponent tuples and Fourier tail cutoffs.')


def binchecks():
    for U,A,b in ((2**20,2**12,100),(2**22,2**13,151),(2**24,2**14,211)):
        pool=pset(b)
        ds=[x*y for x,y in combinations(pool,2) if A<=x*y<2*A]
        assert len(ds)==len(set(ds))
        R=U//A
        pairs={}
        for d in ds:
            for r in range(R//4+1,4*R+1):
                n=d*r
                if U<=n<=2*U+isqrt(U):
                    pairs[n]=1+pairs.get(n,0)
        denom=32*isqrt(U)
        checked={n for n,m in pairs.items() if m==sum(n%d==0 for d in ds)}
        assert len(checked)==len(pairs)
        sq=general=0
        # Check the transfer interval at either end of a range of centres.
        for q in list(range(U,2*U,107))+[p*p for p in pset(isqrt(2*U)) if p*p>=U]:
            for n in range(q+q//denom+1,(q*4*denom-1)//(4*denom-9)+1):
                # Use 1+x < exp(x) < 1/(1-x) for 0 < x < 1.
                if n*denom<=q*(denom+1) or n*(4*denom-9)>=4*q*denom: continue
                if n not in pairs:continue
                assert q+2<n and 4*(n-q-1)**2<q
                assert n in checked
                if isqrt(q)**2==q:
                    assert (n-1)%isqrt(q)!=0
                    sq+=1
                else:general+=1
        assert general and sq
        print('U=%d A=%d D=%d N=%d max_multiplicity=%d interval_hits=%d square_hits=%d'%
               (U,A,len(ds),len(pairs),max(pairs.values()),general,sq))


def fourier():
    # For this finite transform test use a piecewise linear density on [1,2].
    D=(5,7,9)
    U=40
    R=8
    eta=mp.mpf('0.09')
    def psi(x):
        return max(0,2-4*abs(x-mp.mpf('1.5')))
    def cumul(x):
        if x<=1:return 0
        if x<=mp.mpf('1.5'):return 2*(x-1)**2
        if x<2:return 1-2*(x-2)**2
        return 1
    ends=range(R//4+1,4*R+1)
    pairs=[(mp.log(d*r),mp.mpf(1)/(d*r)) for d in D for r in ends]
    bounds=[(mp.log(d*R//4),mp.log(d*4*R),mp.mpf(1)/d) for d in D]
    def Fz(z):return mp.fsum(a*psi((w-z)/eta)/eta for w,a in pairs)
    def Gz(z):return mp.fsum(a*(cumul((b-z)/eta)-cumul((c-z)/eta)) for c,b,a in bounds)
    H=mp.fsum(mp.mpf(1)/d for d in D)
    for j in range(17):
        assert abs(Gz(mp.log(U)+(mp.log(2)+eta)*j/16)-H)<mp.mpf('1e-68')
    grid={w-x*eta/2 for w,a in pairs for x in (2,3,4)}
    grid.update(w-x*eta/2 for c,b,a in bounds for w in (c,b) for x in (2,3,4))
    mesh=sorted(grid)
    # On each segment F-G is quadratic. Integrate against exp(-it z)
    # from its values at both ends and the midpoint.
    f=[Fz(x)-Gz(x) for x in mesh]
    pieces=[]
    for i,(x,y) in enumerate(zip(mesh,mesh[1:])):
        h=y-x
        mid=(x+y)/2
        v=Fz(mid)-Gz(mid)
        c=2*(f[i]+f[i+1]-2*v)/h**2
        b=(f[i+1]-f[i])/h-h*c
        pieces.append((x,h,f[i],b,c))
    def moment(t,h,k):
        if not t:return h**(k+1)/(k+1)
        z=-mp.j*t
        val=mp.expm1(z*h)/z
        for j in range(1,k+1):
            val=(h**j*mp.exp(z*h)-j*val)/z
        return val
    for t in [0,mp.mpf('0.125'),-3,17,63,256]:
        lhs=mp.fsum(mp.exp(-mp.j*t*x)*mp.fsum(v*moment(t,h,k) for k,v in enumerate((a,b,c)))
                    for x,h,a,b,c in pieces)
        P=mp.fsum(mp.power(d,-1-mp.j*t) for d in D)
        Q=mp.fsum(mp.power(r,-1-mp.j*t) for r in ends)
        I=mp.log(16) if not t else (mp.power(4*R,-mp.j*t)-mp.power(R//4,-mp.j*t))/(-mp.j*t)
        kernel=mp.exp(mp.j*3*eta*t/2)*mp.sinc(eta*t/4)**2
        assert abs(lhs-kernel*P*(Q-I))<mp.mpf('1e-60')
    print('Triangular density transform, %d segments, 6 frequencies, error < 1e-60.'%len(pieces))


if __name__=='__main__':
    params()
    binchecks()
    fourier()
    print('PASS')
