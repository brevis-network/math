"""Exact toy computations for divisor-probes.  Data have no cryptographic scale.

Compute the input coefficients by enumeration. Only these coefficients, the
parameters, and a bound for the number of divisors enter the recovery step.
The test uses a smaller sufficient precision derived from (6).
"""
from math import comb, gcd, isqrt, prod


def value(z, p, cap):
    if not z:
        return cap
    j = 0
    while j < cap and z % p == 0:
        z //= p
        j += 1
    return j


def tangent(D):
    L = [0]*(4*D+1)
    L[0], L[1] = 1, -1
    for k in range(1,2*D):
        L[2*k+1] = sum(comb(2*k,2*j+1)*L[2*j+1]*L[2*k-1-2*j]
                       for j in range(k))
        # L' = L^2 - 2L, so the even derivatives use just these odd terms.
    assert L[3] == 2
    return L


def sizes(M, p, D):
    n = M.bit_length()
    A = 4*n*D+n+6
    R = A+max(value(j,p,A) for j in tangent(D)[1::2])+1
    return n,A,R


def jet(F, D, N):
    return [sum((-1)**i*comb(i,j)*x for i,x in enumerate(F)) % N
            for j in range(4*D+1)]


def power_moments(H, M, p, D):
    n,A,R = sizes(M,p,D)
    N, NA = p**R,p**A
    L = tangent(D)
    S = []
    h = H[:]
    while h:
        S.append(h[0])
        h = [((j+1)*h[j+1]+j*h[j])%N for j in range(len(h)-1)]
    m = []
    for a in range(1,4*D,2):
        f = sum(comb(a,j)*pow(M,a-j,N)*L[a-j]*2**j*S[j]
                for j in range(a+1))%N
        div = p**value(L[a],p,R)
        assert f%div == 0 and div*NA < N
        m.append((f//div)*pow(L[a]//div,-1,NA)%NA)
    return m


def solve(m, p, D, A):
    """Minimum-valuation elimination with column swaps, free variables zero."""
    N = p**A
    B = [m[i:i+D]+[-m[i+D]%N] for i in range(D)]
    order = list(range(D))
    rank = 0
    for h in range(D):
        u,i,j = min((value(B[i][j],p,A),i,j) for i in range(h,D)
                    for j in range(h,D))
        if u == A:
            break
        order[h],order[j] = order[j],order[h]
        B[i],B[h] = B[h],B[i]
        for row in B:
            row[j],row[h] = row[h],row[j]
        g = p**u
        inv = pow(B[h][h]//g,-1,N)
        B[h] = [v*inv%N for v in B[h]]
        for i in range(h+1,D):
            mul = B[i][h]//g
            B[i] = [(x-mul*y)%N for x,y in zip(B[i],B[h])]
            assert B[i][h] == 0
        rank += 1
    assert all(not row[D] for row in B[rank:])
    x = [0]*D
    for h in reversed(range(rank)):
        residual = (B[h][D]-sum(B[h][j]*x[j] for j in range(h+1,D)))%N
        x[h],rem = divmod(residual,B[h][h])
        assert not rem
    P = [x[order.index(i)] for i in range(D)]+[1]
    for h in range(D):
        assert sum(y*m[j+h] for j,y in enumerate(P))%N == 0
    return P


def roots(P, p, M):
    n, D = M.bit_length(),len(P)-1
    prefixes = [0]
    max_width = 1
    for j in range(2*n):
        new = []
        budget = 0
        for a in prefixes:
            row = [p**(j*k)*sum(comb(h,k)*P[h]*a**(h-k)
                                 for h in range(k,D+1)) for k in range(D+1)]
            u = min(value(v,p,2*n*D+2) for v in row)
            assert u <= j*D
            f = [v//p**u%p for v in row]
            budget += max(i for i,b in enumerate(f) if b)
            for t in range(p):   # only in these fixed small fields
                if sum(b*t**k for k,b in enumerate(f))%p == 0:
                    new.append(a+t*p**j)
        assert len(new) <= budget <= D
        prefixes = new
        max_width = max(max_width,len(new))
    return {isqrt(v) for v in prefixes if v and isqrt(v)**2 == v
            and M%isqrt(v) == 0},max_width


def recover(H, M, p, D):
    n,A,R = sizes(M,p,D)
    m = power_moments(H,M,p,D)
    P = solve(m,p,D,A)
    return roots(P,p,M), m


def check(F,p,D):
    M = len(F)
    n,A,R = sizes(M,p,D)
    N = p**R
    (out,width),m = recover(jet(F,D,N),M,p,D)
    C = {}
    # From here on the complete divisor list is used as a reference only.
    for d in range(1,M+1):
        if M%d == 0:
            C[d] = (F[d%M]-sum(c for b,c in C.items() if d%b==0))%N
    assert len(C) <= D
    assert all((F[i]-sum(c for b,c in C.items() if i%b==0))%N == 0
               for i in range(M))
    targets = {d for d,c in C.items() if c%p**(n+2)}
    assert targets <= out <= set(C)
    assert m == [sum(c*d**(2*j+1) for d,c in C.items())%p**A
                 for j in range(2*D)]
    return targets,out,width


def main():
    total,distinct,all_equal,count = 0,0,0,0
    for M,p in ((9,5),(15,7),(25,3),(35,3),(45,7),(63,5),(77,3),
                (105,11),(143,3),(225,7),(343,3),(361,5),(385,3)):
        div = [j for j in range(1,M+1) if M%j == 0]
        assert M%p and M%2
        col = len(set((d*d)%p for d in div))
        distinct += col
        all_equal += int(col==1)
        for style in range(5):
            D = len(div)+style%3
            n,A,R = sizes(M,p,D)
            N = p**R
            C = [0,1,-p,p**(n+1),p**(n+2),p**(A+1),-17]
            coeffs = [C[(i+style)%len(C)] for i in range(len(div))]
            if style==0:
                coeffs = [1]*len(div)
            if style==4:
                coeffs = [0]*len(div)
            F = [sum(c for d,c in zip(div,coeffs) if i%d==0)%N for i in range(M)]
            targets,out,width = check(F,p,D)
            count += len(targets)
            total += 1
        print("M",M,"p",p,"divisors",len(div),"distinct squares modulo p",col)
    assert all_equal and count>0
    print("cases",total,"required divisors",count,"full collisions",all_equal)
    print("PASS")


if __name__ == '__main__':
    main()
