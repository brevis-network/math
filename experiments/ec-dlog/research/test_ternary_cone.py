"""Exact tests for the ternary Frobenius/sector identities.

No elliptic-curve or external inputs. Laurent variables and every
coefficient in the small truncations are kept separately.
"""
from collections import Counter
from math import isqrt
from itertools import product


def tri(t):
    return t*(t-1)//2


def filtered(P):
    return {key: value % 3 for key, value in P.items() if value % 3}


def mul(P, Q, K):
    out = Counter()
    for (n,r), x in P.items():
        for (m,s), y in Q.items():
            if n+m <= K:
                out[n+m,r+s] += x*y
    return filtered(out)


def direct(C,K):
    radius = isqrt(2*K)+3
    theta = {(tri(l),l): (-1)**(l%2) for l in range(-radius,radius+1)
             if tri(l) <= K}
    prod = {(0,0): 1}
    for _ in range(C-1):
        prod = mul(prod, theta, K)
    for i in range(3, K+1, 3):
        prod = mul(prod, {(0,0):1,(i,0):-1}, K)
    return prod


def split(x,y,K,g):
    side = [int(x>=0)]
    side += [int(8*K*x >= 5**(2*j)*(2*y+1)) for j in range(g//2+1)]
    side.append(int(y<0))
    changes = [a-b for a,b in zip(side,side[1:])]
    expected = int(x>=0) - int(y<0)
    assert sum(changes) == expected and sum(map(abs, changes)) == abs(expected)
    if not expected:
        return None
    pos = changes.index(expected)
    if pos == 0:
        assert x == 0
    else:
        j = pos-1
        assert (abs(x)**2 <= 2*K if j==g//2 else 2*abs(x) <= 5**(j+1))
        assert (abs(y)-1)*5**j <= 2*K
    return pos


def cones(C, K):
    out = Counter()
    tally = Counter()
    radius = isqrt(2*K)+3
    g = 2
    while 5**g < K:
        g += 1
    for l in range(-radius,radius+1):
        el = C*tri(l)
        if el > K:
            continue
        # Both signs see the same symmetric bound on w before cancellation.
        for w in range(-C*radius, C*radius+1):
            k = w-C*l
            if k >= 0:
                assert split(0,k,K,g) == 0
                if w-C*(1-l)>=0:
                    assert el == C*tri(1-l) and (2*l-1) == -(2*(1-l)-1)
                    tally["reflect"] += 1
                out[el,w] += (-1)**(l%2)
        for b,k in product(range(-radius,radius+1),range(-K-2,K+3)):
            if b == 0:
                continue
            sign = int(b>=0)-int(k<0)
            if not sign:
                continue
            degree = el + tri(b+1) + b*k
            assert degree >= 0
            if degree > K:
                continue
            segment = split(b,k,K,g)
            assert segment and abs(k) <= K
            tally[segment] += 1
            out[degree,C*l+k] += sign*(-1)**((l+b)%2)
    assert tally["reflect"] and tally[g//2+1]
    return filtered(out), tally


# F9 = F3[t]/(t^2+1), encoded by a+3b.
def add(a,b):
    return (a%3+b%3)%3 + 3*((a//3+b//3)%3)


def times(a,b):
    return ((a%3)*(b%3)-(a//3)*(b//3))%3+3*(((a%3)*(b//3)+(a//3)*(b%3))%3)


def pow9(x,j):
    out = 1
    for _ in range(j):
        out = times(out,x)
    return out


def multiply(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = add(c[i+j],times(x,y))
    return c


def value(a):
    y = 0
    for x in a:
        y = add(y,x)
    return y


def blockcheck():
    # m=2,d=2, C0=C1=3. Twist coefficients with the indeterminate fixed.
    hit, total, false_twist = 0,0,0
    for a in product(range(9),repeat=4):
        aa = multiply(a,a)
        b = [pow9(x,3) for x in aa]
        out = value(multiply(aa,b))
        assert out == pow9(value(a),8)
        assert out == (1 if value(a) else 0)
        hit += out==0
        total += 1
        false_twist += value(multiply(aa,aa)) != out
    assert hit == 729 and false_twist > 0
    print("Block identities over F9:",total,"zeros:",hit,"failures omitting twist:",false_twist)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    for C,K in [(3,31),(9,44),(27,68),(81,91)]:
        x,tally = cones(C,K)
        expected = direct(C,K)
        assert x == expected, (C,K,list(set(x.items()) ^ set(expected.items()))[:10])
        print("C, K, nonzero coefficients, reflected terms:",C,K,len(x),tally["reflect"])
    blockcheck()
    print("PASS")
