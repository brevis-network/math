"""Tests for geometric interpolation and iterated simple-root projection.

All data are fixed algebraic examples. Python standard library only.
The four-variable test uses two Laurent equations near U=2 and U=3.
"""

from itertools import product
from math import comb, prod
from series_arithmetic import convolution, power


def geometric(p, g, n, m):
    """Stream coefficient weights at g^(-j) using a truncated geometric product."""
    assert 0 <= m < n and all(pow(g,j,p)!=1 for j in range(1,n+1))
    d = prod((1-pow(g,j,p)) % p for j in range(1,n)) % p
    pm = 1
    gn = pow(g,n,p)
    for j in range(1,m+1):
        pm = pm*(gn-pow(g,j-1,p))*pow(1-pow(g,j,p),-1,p) % p
    last = 0
    for j in range(n):
        x = pow(g,-j,p)
        value = ((1-x)*last-(gn-pow(g,m,p))*pm*pow(x,m+1,p))*pow(1-gn*x,-1,p)%p
        yield x,pow(g,j*m,p)*value*pow(d,-1,p)%p
        if j+1<n:
            d = d*(1-pow(g,-j-1,p))*pow(1-pow(g,n-j-1,p),-1,p)%p
        last = value


def projection_rows():
    rows = moments = 0
    for p,g in ((7,3),(41,6),(257,3)):
        for n in (1,3,5,13,32,57,74):
            if n >= p-1:
                continue
            for m in range(n):
                points = list(geometric(p,g,n,m))
                rows += 1
                for k in range(n):
                    assert sum(y*pow(x,k,p) for x,y in points)%p==(k==m)
                    moments += 1
    print(f"Geometric interpolation: {rows} rows, {moments} exact moments")


def binomials(exponent, p, n):
    power_p = p
    while power_p<=n:
        power_p *= p
    a = exponent % power_p
    val, unit = 0,1
    yield 1
    for j in range(1,n+1):
        if j>a:
            yield 0
            continue
        c,d = a-j+1,j
        while c%p==0:
            c//=p
            val+=1
        while d%p==0:
            d//=p
            val-=1
        unit = unit*c*pow(d,-1,p)%p
        assert val>=0
        yield unit if val==0 else 0


def binomial_tests():
    terms = 0
    for p,a in product((2,3,5,7,11,257),(-513,-27,-3,-1,0,1,3,14,23,100,65537)):
        for j,x in enumerate(binomials(a,p,100)):
            exact = comb(a,j) if a>=0 else (-1)**j*comb(-a+j-1,j)
            assert x==exact%p
            terms+=1
    print(f"Integer exponents: {terms} binomial coefficients including small characteristics")


P,G,K = 257,3,2


def kernel(x, f, derivative, m):
    # All three initial derivatives are 1.
    s = 0
    for j in range(m+1):
        s += pow(x,m-j,P)*pow(x-f,j,P)
    return s*derivative%P


def lift(t):
    # Solve S+S^2-t(1+2S)-t^2=0 and
    # V + V^2 - S (w+V) - t/(w+V)=0 for w in {2,3}.
    x = [0]*(K+1)
    def add(*series):
        return [sum(row)%P for row in zip(*series)]
    def neg(a):
        return [-u%P for u in a]
    def const(c):
        return [c]+[0]*K
    def mul(a,b):
        return convolution(a,b,K+1,P)
    for _ in range(K+1):
        x = add(t,mul(t,t),mul(t,x),mul(t,x),neg(mul(x,x)))
    def solve(w):
        y = [0]*(K+1)
        for _ in range(K+1):
            z = add(const(w),y)
            y = add(neg(mul(y,y)),mul(x,z),mul(t,power(z,-1,K+1,P)))
        return add(const(w),y)
    u,v = solve(2),solve(3)
    # First terms of Theta(uv,t), then a negative power using series division.
    z = mul(u,v)
    theta = add(const(1),neg(z),mul(t,add(mul(z,z),neg(power(z,-1,K+1,P)))))
    return power(theta,-7,K+1,P)


def inner(t,w,offset,R,snodes):
    # Compensation for U^R after clearing the low-t negative U exponents.
    V = offset
    U = (w+V)%P
    assert U
    a = pow(U,-1,P)
    m = 6*K
    c = sum((-1)**j*comb(R+j-1,j)*pow(w,-R-j,P)*pow(V,j,P)
            for j in range(m+1))%P
    vals = []
    for S,_ in snodes:
        f = V+V*V-S*U-t*a
        df = 1+2*V-S+t*a*a
        vals.append(kernel(V,f,df,m)*c*pow(U,R,P)%P)
    return U,vals


def triple(short=False):
    # Select low t, low V and low S with scalar weights. All axes use
    # fixed, complete grids. Large t coefficients still contain Laurent
    # powers when projected, so we deliberately keep the grid independent.
    R = K+2
    vnodes = list(geometric(P,G,2*R+18*K+5,6*K))
    for w,x in product((2,3),vnodes):
        assert (x[0]+w)%P
    # Both inner kernels contribute S powers. Counting only the outer one
    # would give a smaller grid on which coefficient selection aliases.
    sn = (4*K+3) if short else (16*K+5)
    snodes = list(geometric(P,G,sn,2*K))
    # Single denominator t/(w+V) in an inner kernel. Degree <= 6K+1
    # per inner factor. Outer degree <=4K. Theta power degree <=K.
    tn = 17*K+5
    tnodes = [[item for item in geometric(P,G,tn,j)] for j in range(K+1)]
    acc = [0]*(K+1)
    evaluations = 0
    for i,(t,_) in enumerate(tnodes[0]):
        outer = [z*kernel(S,S+S*S-t*(1+2*S)-t*t,1+2*S-2*t,2*K)%P
                 for S,z in snodes]
        nodes = {w:[(*inner(t,w,V,R,snodes),y) for V,y in vnodes] for w in (2,3)}
        total = 0
        for (U,f,wy),(V,g,wz) in product(nodes[2],nodes[3]):
            z = U*V%P
            theta = (1-z+t*(z*z-pow(z,-1,P)))%P
            init = -5
            val = sum((-1)**j*comb(6+j,j)*pow(init,-7-j,P)*
                      pow(theta-init,j,P) for j in range(K+1))%P
            total += wy*wz*val*sum(a*b*c for a,b,c in zip(outer,f,g))
            evaluations += len(outer)
        for j in range(K+1):
            assert tnodes[j][i][0]==t
            acc[j] = (acc[j]+tnodes[j][i][1]*total)%P
    exact = lift([0,1]+[0]*(K-1))
    if short:
        assert exact != acc
        print(f"Negative control: {sn} S nodes lead to aliasing, t jet {acc}")
        return
    assert exact==acc,(exact,acc)
    print(f"Triple residue: {evaluations:,} scalar grid values, t jet {acc}")


if __name__ == "__main__":
    projection_rows()
    binomial_tests()
    triple()
    triple(short=True)
    print("PASS: streamed coefficient selection and three implicit branches")

