"""Finite checks for four-sevenths.md and nested-blocks.md. No asymptotic claim."""
from fractions import Fraction as F
from math import ceil, floor, prod, factorial, isqrt
from collections import Counter
from itertools import product, combinations
from mpmath import mp

mp.dps = 70


def ford_margins():
    count = 0
    for u in range(1000, 5001):
        for half in (F(0), F(1,101), F(1,3), F(1,2), F(100,101)):
            x = u+half
            d = ceil(2*x)
            left, right = ceil(5*x/4), floor(3*x/2)
            assert d <= 3*x and 1 <= left <= right <= d
            assert right-left+1 >= x/5
            assert min(F(left,4), left-x, x-F(right,2)) >= x/4
            assert x-(d+1)/F(2) <= -F(1,2)
            diff = x*x/25 - F(d*d,2000)-F(x*x,200)
            assert diff >= F(3,100)*x*x
            den = 2*(4*d*d)**2
            assert den <= 2592*x**4
            assert diff/den >= 1/(10**5*x*x)
            count += 1
    print('Ford lemma: %d rational parameters, including floor/ceiling boundaries' % count)


def vinogradov():
    # J_{u,d} by independent counts of power sums and finite Fourier inversion.
    cases = checks = 0
    for M,u,d in [(2,2,2),(3,3,2),(3,2,3),(4,2,2),(5,3,2),(6,2,2)]:
        L = [u*(M**i-1)+1 for i in range(1,d+1)]
        sums = Counter(tuple(sum(x**i for x in z) for i in range(1,d+1))
                       for z in product(range(1,M+1),repeat=u))
        J = sum(c*c for c in sums.values())
        assert J >= M**u
        shifts = Counter()
        for x,a in sums.items():
            for y,b in sums.items():
                shifts[tuple(i-j for i,j in zip(x,y))] += a*b
        assert all(w<=J for w in shifts.values())
        assert shifts[(0,)*d] == J and sum(shifts.values()) == M**(2*u)
        checks += len(shifts)
        cols = [[mp.expjpi(2*mp.mpf(v)/l) for v in range(l)] for l in L]
        val = mp.mpf(0)
        for z in product(*(range(l) for l in L)):
            U = sum(prod(col[h*x**i % len(col)] for i,(col,h) in
                      enumerate(zip(cols,z),1)) for x in range(1,M+1))
            val += abs(U)**(2*u)
        assert abs(val/prod(L)-J)<mp.mpf('1e-60')
        # Test both Holder steps before any Fourier majorant.
        for b in range(1,8):
            row = [sum(mp.expjpi(2*mp.mpf(b)*sum((-1)**i*(x*y)**i for i in range(1,d+1))/43)
                       for x in range(1,M+1)) for y in range(1,M+1)]
            eps = [mp.conj(v**u)/abs(v**u) if abs(v)>mp.mpf('1e-53') else 1 for v in row]
            Z = [sum(eps[y-1]*mp.expjpi(2*mp.mpf(b)*sum((-y)**i*w
                     for i,w in enumerate(c,1))/43) for y in range(1,M+1)) for c in sums]
            S = sum(v*w for v,w in zip(Z,sums.values()))
            assert abs(S-sum(abs(v)**u for v in row)) < mp.mpf('1e-57')
            assert abs(sum(row))**u <= M**(u-1)*abs(S)+mp.mpf('1e-55')
            assert abs(S)**(2*u) <= (M**u)**(2*u-2)*J*sum(abs(z)**(2*u) for z in Z)+mp.mpf('1e-43')
            cases += 1
    print('Power sums: 6 Fourier identities, %d shifts, %d two-step Holder checks' % (checks,cases))


def mass():
    def omega(x):
        p, v = 2, 0
        while p*p <= x:
            while x%p==0:
                x//=p
                v+=1
            p+=1
        return v+(x>1)
    # At the left endpoint the condition x*eta>1 is equivalent to P>4096.
    # Retain the failure below that cutoff as a boundary check.
    assert all((P*P>4096*P)==(P>4096) for P in range(3000,5001))
    groups = total = checks = 0
    for primes, N, a, j in [((5,7,11),5,3,2),((7,11,13,17),7,2,3),
                                  ((11,13,17),9,4,2),((3,5,7),4,2,4)]:
        m = Counter()
        proj = Counter(prod(z) for z in product(primes,repeat=a))
        assert max(proj.values())<=factorial(a)
        counts = Counter(prod(z) for z in product(range(N+1,2*N+1),repeat=j))
        for r,c in proj.items():
            for w,v in counts.items():
                m[2*r*w] += c*v
        assert sum(m.values())==len(primes)**a*N**j
        for h,v in m.items():
            assert v <= (a+j)**omega(h//2)
        groups += len(m)
        total += sum(m.values())
        # Intersecting short log intervals have integer centres in a bounded range.
        for P in (5000, 10000, 30000, 60000, 100000, 1000000):
            K=isqrt(4096*P)
            for x in range(P,2*P+1,max(1,P//101)):
                assert x*x>4096*P and 9<4*K
                # e^u-1 <= 2*u, u=9/(4K). Check 9*x/(2*K) < sqrt(x)/2.
                assert 81*x < K*K
                assert (2*x)**2 < (2*K)**2*(4*x)
                checks += 1
    print('Lower endpoint x*eta>1: 2001 comparisons across P=4096')
    print('Product weights: %d tuples, %d distinct outputs, %d centre bounds' % (total, groups,checks))


def gram():
    def inner(v,u):
        return sum(x*mp.conj(y) for x,y in zip(v,u))
    num = packs = 0
    for pool,r in [((2,3,5),2),((3,5,7),2),((2,3,5),3)]:
        probs = [mp.mpf(1)/len(pool)]*len(pool)
        w = Counter(prod(z) for z in product(pool,repeat=r))
        H = max(w)
        x = [mp.sqrt(H)*w[m]/len(pool)**r for m in range(1,H+1)]
        assert abs(inner(x,x)-H*sum(c*c for c in w.values())/mp.mpf(len(pool))**(2*r))<mp.mpf('1e-55')
        times = [mp.mpf(i)/3 for i in range(-32,33)]
        A = [sum(y*mp.exp(-mp.j*t*mp.log(m)) for y,m in zip(probs,pool)) for t in times]
        u = [[mp.exp(mp.j*t*mp.log(m))/mp.sqrt(H) for m in range(1,H+1)] for t in times]
        for i in range(len(A)):
            assert abs(inner(x,u[i])-A[i]**r) < mp.mpf('1e-53')
            num+=1
        for step,h in product([1,2,4,8],[2,3,4]):
            good = [i for i,y in enumerate(A) if abs(y)>mp.mpf(h)/5]
            # Use exact integer indices to avoid comparing rounded multiples of 1/3.
            keep = []
            for i in good:
                if not keep or i-keep[-1]>=3*step:
                    keep.append(i)
            assert all(any(abs(i-j)<=3*step for j in keep) for i in good)
            delta = max([abs(inner(u[i],u[j])) for i,j in combinations(keep,2)] + [0])
            lhs = sum(abs(A[i])**(2*r) for i in keep)
            rhs = inner(x,x)*(1+len(keep)*delta)
            assert lhs<=rhs+mp.mpf('1e-53')
            assert len(good) <= (1+6*step)*len(keep)
            packs+=1
    print('Gram bound: %d powered inner products, %d packing and norm checks' % (num,packs))


def exponents():
    sets=set(F(x,m) for m in range(7,96) for x in range(1,m) if F(4,7)<=F(x,m)<=F(7,8))
    for b in sets:
        v=4*b/7
        assert b/2<v<=F(1,2)
        assert 2*b-1 >= max(0,1-3*b/2)
        assert (2*b-1 == 1-3*b/2) == (b==F(4,7))
        assert b*F(3,7)<v
        assert (1-b)*F(4,7)+F(3,7)==1-v
        if b==F(4,7):
            assert 2-2*b == F(3,2)-F(3,2)*(1-b)
    assert F(16,49)<F(1,3)==F(4,7)*F(7,12)
    assert F(4,7)*F(7,8)==F(1,2)
    assert (10**8)**7*(2*10**8)**4 < (10**15)**7
    assert (10**8)**7*F(1,10**21)**4 == F(1,10**28)
    assert 10**8 * (10**4)**3 > (4*1500*10**5*10**8)
    for z in range(1,128):
        for x in range(1,10):
            H=F(10000*x,z)
            L=F(10**7*x*x,z)
            target=10**10*L**2*z/H**3
            t=isqrt((target.numerator-1)//target.denominator)+1
            assert (t-1)**2 < target
            assert t*t*H**3 >= 10**10*L**2*z
    print('Scaling: %d rational exponents, 1143 Gram length inequalities, 16/49 < 1/3' % len(sets))


if __name__=='__main__':
    ford_margins()
    vinogradov()
    mass()
    gram()
    exponents()
    print('PASS')
