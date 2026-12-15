"""Numerical and exact checks for auxiliary-orders.md and hasse-products.md."""
from collections import Counter
from fractions import Fraction as Rat
from itertools import combinations_with_replacement, product
from math import comb, factorial, floor, gcd, isqrt, prod
from mpmath import mp

mp.dps=68


def auxiliary_orders():
    # A scaled convolution, independent of any field size asymptotics.
    atoms = (5,7,11,13)
    free = list(range(4,17))
    multiplicity = Counter()
    omega = [0] * 200
    for v in range(2,len(omega)):
        p = next(i for i in range(2,v+1) if not v%i)
        omega[v] = omega[v//p] + 1
    for u,v in product(product(atoms,repeat=3),product(free,repeat=2)):
        multiplicity[2*prod(u)*prod(v)] += 1
    for h,num in multiplicity.items():
        factors = h//2
        count = 0
        for p in (2,3,5,7,11,13):
            while factors%p==0:
                factors //=p
                count += 1
        assert factors==1 and num <= 5**count
    assert sum(multiplicity.values())==4**3*13**2
    for u in combinations_with_replacement(atoms,3):
        assert sum(prod(y)==prod(u) for y in product(atoms,repeat=3))<=factorial(3)
    for t in (mp.mpf('0.175'),mp.mpf(2),mp.mpf(25),mp.mpf(560)):
        lhs=sum(n*mp.exp(-1j*t*mp.log(h)) for h,n in multiplicity.items())
        rhs=mp.exp(-1j*t*mp.log(2))*sum(mp.exp(-1j*t*mp.log(p)) for p in atoms)**3
        rhs*=sum(mp.exp(-1j*t*mp.log(d)) for d in free)**2
        assert abs(lhs-rhs)<mp.mpf('1e-56')
        tri=mp.quad(lambda v:(1-abs(v))*mp.exp(-1j*v*t),[-1,0,1])
        assert abs(tri-mp.sinc(t/2)**2)<mp.mpf('1e-50')
    print(f'Even product convolution: {sum(multiplicity.values())} tuples, {len(multiplicity)} integers, maximum multiplicity {max(multiplicity.values())}')


def ratio_pairs():
    cases=same=distinct=0
    for B,H in product((1,2,4,7,11,14,19),repeat=2):
        idx=list(product(range(B,2*B),range(H,2*H)))
        freqs=Counter(Rat(h,b) for b,h in idx)
        direct=0
        for b,h in idx:
            g=gcd(b,h)
            counts=Counter(abs(h*bb-hh*b) for bb,hh in idx)
            direct += counts[0]
            for d, n in counts.items():
                assert d%g == 0 and n <= 4*g
            assert max(counts) < 4*B*H
        assert direct == sum(z*z for z in freqs.values())
        same+=direct
        distinct+=(H*B)**2-direct
        cases+=1
    print(f'Ratio pairs over {cases} boxes: equal {same}, unequal {distinct}')


def poisson():
    # The compact test spline is centred at 3/8.  It is the sum of 12
    # independent uniforms, each of width 1/(4*12), translated to the support.
    r=12
    def density(x):
        if x<=mp.mpf('0.25') or x>=mp.mpf('0.5'):
            return mp.mpf(0)
        w=(x-mp.mpf('0.25'))*(4*r)
        return (4*r)*sum((-1)**j*comb(r,j)*(w-j)**(r-1) for j in range(floor(w)+1))/factorial(r-1)
    count=hits=0
    for s in (236,457,859):
        q=s*s
        for a,b in ((11,3),(5,13),(7,9),(11,8)):
            m=a*b
            for p in (1,2,3,5):
                if gcd(p,m)>1:continue
                u=pow(m,-1,p) if p>1 else 0
                center=mp.mpf(q+1)/(m*p)-mp.mpf(u)/p
                width=mp.mpf(s)/(m*p)
                lhs=sum(density((j-center)/width) for j in range(floor(center)-1,floor(center+width)+2))
                rhs=mp.mpf(1)
                # Symmetric Fourier sum, testing both the shift and sign.
                for h in range(1,360):
                    freq=width*h
                    rhs+=2*mp.cos(2*mp.pi*(h*center+freq*3/8))*mp.sinc(mp.pi*freq/(4*r))**r
                rhs*=width
                error=2*width*(4*r/(mp.pi*width))**r/(r-1)/mp.mpf(359)**(r-1)
                assert abs(rhs-lhs) <= error + mp.mpf('1e-56')
                assert error < mp.mpf('1e-10')
                count+=1
                hits+=int(lhs>0)
    print(f'Shifted Poisson identities: {count}, including {hits} nonempty sums, absolute error below 1e-10.')


def classes():
    def chi(c,p):
        return (0,1,-1)[0 if c%p==0 else (1 if pow(c,(p-1)//2,p)==1 else 2)]
    n=0
    for q in (2**11,3**9,5**6,7**6,11**3,65537):
        for r,s in product((3,5,7,11,13,17,19),repeat=2):
            lhs=sum(chi(t*t-4*q,r)*chi(t*t-4*q,s) for t in range(r*s))
            if r!=s:
                assert lhs==(-1 if q%r else r-1)*(-1 if q%s else s-1)
            else:
                assert 0<=lhs<=r*s
            n+=1
    print(f'Complete periods for the local terms of the second moment: {n}')


def powers():
    cases=0
    for j in range(1,101):
        tau=Rat(1,1000*j)
        for s,t,z in product(range(3),repeat=3):
            m=Rat(1,2)-tau*(1+Rat(s,2))
            n=Rat(1,8)-tau*Rat(t,2)
            v=tau*Rat(z,200)
            h=m+n-Rat(1,2)+v+tau/100
            f=1-v-m-n+h
            assert h>0
            assert (h-n)/2<=-49*tau/100
            assert h+f/4-m/2<=-191*tau/400
            assert h-f/4<=-393*tau/400
            assert 1-m-n+tau <= Rat(3,8)+4*tau
            assert 12*(Rat(3,8)+4*tau)<Rat(214,100)**2
            cases+=1
    print(f'Exact endpoint checks for the three exponent inequalities: {cases}')


if __name__=='__main__':
    auxiliary_orders()
    ratio_pairs()
    poisson()
    classes()
    powers()
