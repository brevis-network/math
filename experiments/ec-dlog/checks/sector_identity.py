"""A joint finite identity for the sector decomposition and redundant digits.

The example is Lambda(t) H_3(1+t+t^2+t^4,t) through t^9.
No elliptic-curve input is used. We compute its independent Jacobi product,
then reconstruct an ordinary polynomial over F_65537 from field samples.
"""

from collections import Counter
from itertools import product
from math import isqrt, prod

from residue_shell import low_digits, norm


P = 65537
B, u, b, K = 5, 2, 3, 9
# These integer weights actually work over Z, as verified below. Unlisted
# shells (including every j > 5) have zero weight.
WEIGHTS = {1: (-3, 0, 0, 0, 0, 1), 2: (-7, 1, -1, 0, 0, 1),
           3: (-11, -3, 3, -2, 0, 1)}
Z = [1,1,1,0,1]+[0]*(K-4)
UNIT = [1]+[0]*K


def mul(a,b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) % P for n in range(K+1)]


def inv(a):
    b = [pow(a[0],-1,P)]
    for n in range(1,K+1):
        b.append(-b[0] * sum(a[i]*b[n-i] for i in range(1,n+1)) % P)
    assert mul(a,b) == UNIT
    return b


def power(a,j):
    if j < 0:
        return power(inv(a),-j)
    c = UNIT
    for _ in range(j):
        c = mul(c,a)
    return c


def jacobi():
    # The initial denominator theta(1,0)=0 is removed before substitution.
    out = [(UNIT[i]+Z[i]+mul(Z,Z)[i]) % P for i in range(K+1)]
    for n in range(1,K+1):
        def f(k):
            y = power(Z,k)
            return [((i == 0) - (y[i-n] if i>=n else 0)) % P for i in range(K+1)]
        out = mul(out,power(f(0),3))
        out = mul(out,mul(f(b),f(-b)))
        out = mul(out,inv(mul(f(1),f(-1))))
    return out


def ball(r, radius_squared):
    if r == 0:
        yield ()
        return
    for v in range(-isqrt(radius_squared),isqrt(radius_squared)+1):
        for tail in ball(r-1,radius_squared-v*v):
            yield (v,)+tail


def tri(l):
    return l*(l-1)//2


def interval(nu,k):
    # H_lambda for lambda_0=1/(4K), lambda_1=B^2/(4K).
    h0 = 8*K*nu >= 2*k+1
    h1 = 8*K*nu >= B**2*(2*k+1)
    return (int(nu>=0)-h0,h0-h1,h1-int(k<0))


def digits():
    out = {}
    for h,c in WEIGHTS.items():
        tbl = low_digits(B,u,0,h,c)
        assert len(tbl)==B**h
        rows = []
        for key,bucket in tbl.items():
            assert sum(c[j] for _,j,_ in bucket)==1
            for d,j,raw in bucket:
                assert j == sum(norm(r,s,0) for r,s in raw)
                assert max(map(abs,d)) <= 5
                rows.append((d,c[j]))
        out[h] = rows
    return out


def collect():
    table = digits()
    totals = Counter()
    slopes = reflections = checked = outside = 0
    shifts = [0,0,0]
    bounds = [0,0,0]
    seen = Counter()
    raw = 0

    def save(E, ds, weight, side):
        nonlocal raw
        assert E >= 0
        for j,d in enumerate(ds):
            shifts[j] = max(shifts[j],-d)
            bounds[j] = max(bounds[j],d)
        totals[(E,)+ds] += weight
        seen[side] += 1
        raw += 1

    # Check every small pair of signed indices independently of the weights.
    for nu,k in product(range(-17,18),range(-80,81)):
        parts = interval(nu,k)
        assert sum(parts)==int(nu>=0)-int(k<0)
        assert sum(map(abs,parts))==abs(sum(parts))
        E = tri(nu+1)+nu*k
        if sum(parts) and E<=K:
            if parts[0]:
                assert nu == 0
            if parts[1]:
                assert abs(nu)<=B//2 and abs(k)<=2*K+1
            if parts[2]:
                assert abs(nu)**2<=2*K and abs(k)*B<=B+2*K
        slopes += 1

    # First and middle sectors. Nonzero-weight low digits have |r+2s|<=5.
    # |L|<=11, |w|<=36 imply |v_L|<=3, |v_w|<=2. The middle sector has
    # |l|<=5, |nu|<=2, |k|<=19, giving |v_l|<=2, |v_k|<=1.
    for ((d,e),a),((f,),c) in product(table[2],table[1]):
        for t,v in ball(2,13):
            L = d+B*t
            if L%2 == 0:
                continue
            l = (L+1)//2
            w = e+B*f+B**2*v
            k = w-b*l
            if k<0:
                continue
            assert interval(0,k)==(1,0,0)
            ds = e,f,v
            assert e+B*f+B**2*v==w
            save(tri(l),ds,a*c*(-1 if l%2 else 1),0)
            other = w-b*(1-l)
            if other>=0:
                assert -d+B*(-t) == 2*(1-l)-1
                assert tri(l)==tri(1-l)
                if abs(w)>4*K:
                    outside += 1
                reflections += 1
        for t,v,nu in ball(3,9):
            l,k = d+B*t,e+B*f+B**2*v
            h = interval(nu,k)[1]
            if h:
                E = tri(l)+tri(nu+1)+nu*k
                ds = b*d+e,b*t+f,v
                assert sum(B**i*ds[i] for i in range(3))==b*l+k
                save(E,ds,a*c*h*(-1 if (l+nu)%2 else 1),1)
            checked += 1

    # Final sector. |l|<=5, |nu|<=4, |k|<=4 give |v| <= (2,1,1).
    for (d,e,f),a in table[3]:
        for t,v,w in ball(3,6):
            l,nu,k = d+B*t,e+B*v,f+B*w
            h = interval(nu,k)[2]
            if h:
                E = tri(l)+tri(nu+1)+nu*k
                ds = b*d+f,b*t+w,0
                assert ds[0]+B*ds[1] == b*l+k
                save(E,ds,a*h*(-1 if (l+nu)%2 else 1),2)
            checked += 1

    assert outside and all(seen.values())
    terms = [(key,value) for key,value in totals.items() if value]
    print(f"Sector boundaries {slopes}, noninitial combinations {checked}, "
          f"reflected terms {reflections} ({outside} beyond the core)")
    print(f"Nonzero-weight terms by sector {list(seen[i] for i in range(3))}, "
          f"{raw} expanded, {len(terms)} distinct nonzero exponent tuples")
    return terms,shifts,bounds


def evaluate(poly,x):
    y=0
    for v in reversed(poly):
        y = (y*x+v)%P
    return y


def interpolate(terms,shifts,bounds):
    # Coefficient powers B^i were moved into the formal units before
    # choosing any evaluation point. Powers of t come from the full E,
    # including E > K. We use a multiplicative coset of roots of unity.
    bases = [power(Z,B**i) for i in range(3)]
    inverses = [inv(f) for f in bases]
    maxE = max(k[0] for k,_ in terms)
    deg = maxE+K*sum(bd+2*s for bd,s in zip(bounds,shifts))
    n = 1<<deg.bit_length()
    assert n<=65536 and (P-1)%n == 0
    g = pow(3,(P-1)//n,P)
    assert pow(g,n,P)==1 and pow(g,n//2,P)!=1
    def good(x):
        return all(evaluate(f,x) for f in bases+inverses)
    for offset in range(1,P):
        xs = [offset*pow(g,j,P)%P for j in range(n)]
        if all(good(x) for x in xs):
            break
    else:
        raise AssertionError("There is no good sample coset")

    def value(x):
        factor = prod(pow(evaluate(f,x),s,P) for f,s in zip(inverses,shifts)) % P
        p = []
        for f,bd,s in zip(bases,bounds,shifts):
            y = evaluate(f,x)
            p.append([pow(y,j,P) for j in range(s+bd+1)])
        q,r,t = p
        a,d,e = shifts
        powers = [pow(x,j,P) for j in range(maxE+1)]
        return factor*sum(c*powers[E]*q[i+a]*r[j+d]*t[k+e]
                          for (E,i,j,k),c in terms) % P
    samples = list(map(value,xs))
    # This is finite-field coefficient selection, separate from the complex
    # approximate transform in the main text.
    def coef(i):
        step = pow(g,-i,P)
        z = 1
        a = 0
        for y in samples:
            a = (a+y*z)%P
            z = z*step%P
        return a*pow(n,-1,P)*pow(offset,-i,P)%P
    ans = [coef(i) for i in range(K+1)]
    assert ans==jacobi(),(ans,jacobi())
    assert all(coef(i)==0 for i in (deg+1,n-1) if i<n)
    assert any(coef(i) for i in range(K+1,2*K+2))
    print(f"F_{P}: maximum t exponent {maxE}, ordinary degree bound {deg}, "
          f"nodes {n}, shifts {shifts}, coset offset {offset}")
    print(f"PASS: Jacobi product and recovered coefficients to degree {K}: {ans}")


if __name__ == "__main__":
    interpolate(*collect())

