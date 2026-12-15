"""A fixed test of the joint univariate reduction, including the sharper windows.

Only the finite algebraic identities are evaluated here. The small scalar
sums are expanded directly. The numerical Gram algorithm is not used.
"""

from collections import Counter
from itertools import product
from math import isqrt
from sage.all import GF, PolynomialRing
from tate_identities import (invariants, tate_family, sign, triangular, same, theta)


def theta_windows(order):
    u = isqrt(2*order) + 1
    box = range(-u, u+2)
    # Each entry is (signed coefficient, power of t, power of the point).
    square, quotient = [], []
    for bit in (0,1):
        for j,a in product(box, repeat=2):
            square.append((sign(bit), j*(j+bit-1) + a*(a-bit), 2*j+bit))
        for left,right,r in product(range(u+1), range(u+1), range(3)):
            j = left + right + bit
            quotient.append((sign(j), triangular(j+1), 3*(left-right)+r))
    for j,nu,k in product(box,range(1,u+1),range(order+1)):
        bideg = triangular(j) + triangular(nu+1) + nu*k
        quotient.append((sign(j+nu), bideg, 3*j+k))
        quotient.append((-sign(j+nu), bideg, 3*j-k-1))
    return square, quotient


def collect(order):
    squares, quotients = theta_windows(order)
    # Sum over i=-1,0,1 of (1+S)^{i(i-1)/2} W_(i,1)^2 C_(3,(-i,1)).
    # The intentionally small, overlapping shifts give both signs in the
    # Laurent exponents. Collecting is used only to speed up the finite test.
    buckets = Counter()
    for i in (-1,0,1):
        a,b = i*i-i, i*i+i
        abc = (-2*a-8*b, -2*(1-i)-8*(1+i), 6*i)
        constants = (2*a+8*(1+b), -1, triangular(i))
        shift = 2*triangular(i)+triangular(-3*i)-triangular(-i)
        for (sign1,d1,n1), (sign2,d2,n2) in product(squares, quotients):
            key = (d1+d2, shift+i*(n1-n2), 3+n1+n2, *abc, *constants)
            buckets[key] += sign1*sign2
    coeff = [(v,k) for k,v in buckets.items() if v]
    return coeff, 3 * len(squares) * len(quotients)


def independent_input(a, xs, ys):
    a1, a2, a3, _, _ = a
    x1,x2 = xs
    b2, b4, b6, b8, *_ = invariants(a)
    delta = x2-x1
    y1,y2 = ys
    def xplus(m):
        if m == 0:
            return x2
        y = y1 if m == 1 else -y1-a1*x1-a3
        slope = (y2-y)/delta
        return slope**2+a1*slope-a2-x1-x2

    def w(i):
        return -delta if i == -1 else delta.parent()(1)

    def quotient(m):
        x = xplus(m)
        return (3*x**4+b2*x**3+3*b4*x**2+3*b6*x+b8)*w(m)**8

    S = delta.parent().gen()
    return sum((1+S)**triangular(i)*w(i)**2*quotient(-i) for i in (-1,0,1))


def good_node_interpolation(P, bases, terms, order, modulus):
    # Power shifts in the truncated series ring, then ordinary representatives.
    ranges = [sorted(set(es)) for es in zip(*(row for _,row in terms))]
    shifts = [max(-es[0],0) for es in ranges]
    assert shifts[0] == 0 and max(shifts) > 0
    ordinary = [P(v.polynomial()) for v in bases]
    corrections = [P((1/v).polynomial()) if h else P.one()
                   for v,h in zip(bases,shifts)]
    factor = P.one()
    for p,h in zip(corrections,shifts):
        factor *= p**h
    bound = int(factor.degree()+max(sum(g.degree()*(e+h)
                                         for g,e,h in zip(ordinary,exps,shifts))
                                     for _,exps in terms))
    assert bound < modulus-1
    nodes = []
    for r in range(modulus):
        if factor(r) and all(g(r) for g in ordinary):
            nodes.append(P.base_ring()(r))
            if len(nodes) == bound+1:
                break
    assert len(nodes) == bound+1 and not nodes[0].is_zero()
    # Evaluate all nodes directly. Python integers suffice for these primes.
    common = [int(factor(r)) for r in nodes]
    mono = []
    for j,(g,h,exps) in enumerate(zip(ordinary,shifts,ranges)):
        vals = [int(g(r)) for r in nodes]
        if len(exps)==1:
            # Shared terms are multiplied into the outside factor.
            common = [x*pow(y, exps[0]+h, modulus)%modulus for x,y in zip(common,vals)]
        else:
            mono.append((j,{e:[pow(y,e+h,modulus) for y in vals] for e in exps}))
    total = [0]*len(nodes)
    for v,key in terms:
        powers = [table[key[j]] for j,table in mono]
        values = [v] * len(nodes)
        for row in powers:
            values = [x*y for x,y in zip(values,row)]
        total = [x+y for x,y in zip(total,values)]
    pairs = [(r,P.base_ring()(x*y)) for r,x,y in zip(nodes,common,total)]
    result = P.lagrange_polynomial(pairs)
    assert result.degree() > order
    return result, bound


def main():
    ell, order = 4001, 3
    P = PolynomialRing(GF(ell),'t')
    t, scale, lam, a, xs, _, branches = tate_family(ell,order,True)
    S = t.parent().gen().add_bigoh(order+1)
    rev = t.reverse()
    same(rev(t),S,order)
    terms, raw = collect(order)
    assert len(terms) < raw
    print(f"Four boxes and duplication: {raw} terms, {len(terms)} nonzero exponent tuples")
    # The second example in the manuscript, taking two different formal
    # branches. The arithmetic on the right uses no theta functions.
    for i,j in ((0,0),(0,1)):
        u,y = branches[0][i]
        w,h = branches[1][j]
        series = [t,u,w,theta(u,t,order),theta(w,t,order),theta(u*w,t,order),
                  scale*lam,lam,1+S]
        in_t = [x(rev).add_bigoh(order+1) for x in series]
        same(in_t[0],S,order)
        H, bound = good_node_interpolation(P,in_t,terms,order,ell)
        recovered = sum(H[k]*t**k for k in range(order+1))
        direct = independent_input(a,xs,(y,h))
        same(direct,recovered,order)
        print(f"Branch {(i,j)}: {bound+1} nodes, degree {H.degree()}, jet {direct.list()[:order+1]}")


if __name__ == '__main__':
    main()
