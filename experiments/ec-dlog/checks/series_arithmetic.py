"""Small, exact cross-checks of the polynomial and stream identities.

Uses only Python's standard library. The samples are fixed polynomial data.
Each comparison uses an independent formula for its expected answer.
"""

from fractions import Fraction
from itertools import product
from math import comb, prod


def convolution(a, b, size, field):
    c = [0] * size
    for j, x in enumerate(a[:size]):
        for l, y in enumerate(b[:size-j]):
            c[j+l] = (c[j+l] + x*y) % field
    return c


def evaluate(a, x, field):
    acc = 0
    for c in reversed(a):
        acc = (acc*x + c) % field
    return acc


def power(a, e, size, field):
    if e < 0:
        inv = [pow(a[0], -1, field)]
        while len(inv) < size:
            k = len(inv)
            inv.append((-inv[0] * sum(a[i]*inv[k-i]
                                        for i in range(1, min(len(a), k+1)))) % field)
        a, e = inv, -e
    result = [1] + [0]*(size-1)
    for _ in range(e):
        result = convolution(result, a, size, field)
    return result


def coefficient_of_interpolant(pairs, k, field):
    # Lagrange basis via a full multiplicative-group coefficient sum.
    total = 0
    for x, y in pairs:
        denom = prod((x-u) for u, _ in pairs if u != x) % field
        num = sum(pow(r, -k, field) * (prod((r-u) for u, _ in pairs if u != x) % field)
                  for r in range(1, field)) % field
        total -= num * y * pow(denom, -1, field)
    return total % field


def ordinary_representatives():
    # One nonunit, one invertible series with a negative exponent and one
    # other nonconstant basis. Some of their representatives vanish at nodes.
    field, degree = 113, 4
    t = [0, -1, 1]
    u = [1, -1, 2]
    v = [1, 0, -1]
    size = degree + 1
    expected = [0]*size
    powers = []
    for x, y in product(range(3), range(-1, 3)):
        a = (x-y)*(x-y-1)//2
        b = x*y-2
        c = (x+y)**2
        term = [1]
        for g, e in ((t,a),(u,b),(v,c)):
            term = convolution(term, power(g,e,size,field), size,field)
        expected = [(i+j) % field for i, j in zip(term, expected)]
        powers.append((a,b+4,c,4))
    inv_u = power(u,-1,size,field)
    bases = (t, u, v, inv_u)
    bound = max(sum((len(g)-1)*e for g,e in zip(bases,p)) for p in powers)
    assert bound < field-1
    raw = [0] * (bound+1)
    for ps in powers:
        term = [1]
        for g,e in zip(bases,ps):
            term = convolution(term, power(g, e, bound+1, field), bound+1, field)
        raw = [(i+j) % field for i,j in zip(term,raw)]
    assert raw[:size] == expected
    assert any(raw[size:])
    pairs = []
    skipped = []
    for r in range(field):
        vals = [evaluate(g,r,field) for g in bases]
        if not all(vals):
            skipped.append(r)
            continue
        z = sum(prod(pow(g,e,field) for g,e in zip(vals,ps)) for ps in powers) % field
        pairs.append((r,z))
        if len(pairs) == bound + 1:
            break
    assert len(pairs) == bound + 1 and skipped
    obtained = [coefficient_of_interpolant(pairs,k,field) for k in range(size)]
    assert obtained == expected
    # A negative control. Substituting r before selecting representatives
    # would usually replace inv_u(r) by 1/u(r), which need not agree.
    assert any(evaluate(inv_u,r,field)*evaluate(u,r,field)%field != 1 for r,_ in pairs)
    print(f"Interpolation: {len(pairs)} good nodes, {len(skipped)} rejected, jet {obtained}")


def implicit():
    # Dictionaries (a,b) -> c for terms c S^a W^b in H(S,W).
    field, order = 101, 9
    examples = [
        {(1,0):1,(0,2):1},
        {(1,0):3,(1,1):4,(0,2):-5,(2,0):1,(0,3):1},
        {(2,0):2,(0,2):4,(2,2):3,(1,3):7,(0,4):1},
    ]
    for case, H in enumerate(examples):
        assert all(2*a+b >= 2 for a,b in H)
        w = [0] * (order+1)
        for _ in range(order):
            fresh = [0]*(order+1)
            for (a,b),v in H.items():
                wb = power(w,b,order+1,field)
                for i in range(a,order+1):
                    fresh[i] = (fresh[i]+v*wb[i-a])%field
            w = fresh
        # Compare to a bivariate coefficient formula extracted by orthogonality.
        # No exponent wraps, since both degrees are < field-1.
        for i in range(1,order+1):
            total = 0
            for k in range(1,2*i):
                assert max(k*max(a,b) for a,b in H) < field-1
                val = 0
                for s,y in product(range(1,field),repeat=2):
                    h = sum(v*pow(s,a,field)*pow(y,b,field)
                            for (a,b),v in H.items()) % field
                    val += pow(s,-i,field)*pow(y,1-k,field)*pow(h,k,field)
                total += pow(k,-1,field)*val
            assert w[i] == total%field
            if case == 0:
                assert w[i] == (comb(2*i-2,i-1)//i)%field
    print(f"Implicit coefficient extraction: {len(examples)*order} identities")


def stream_crt():
    ps = [101,103,107,109,113,127,131,137,139]
    modulus = prod(ps)
    scale = 1 << (8*len(ps)-1).bit_length()
    values = [0, 1, -1, 7, -7, modulus//8, -(modulus//8), 10**12, -10**12]
    for target, c in product((2,3,23,43), values):
        weights = [c*pow(modulus//p,-1,p)%p for p in ps]
        estimate = sum(scale*u//p for u,p in zip(weights,ps))
        rounded = (estimate+scale//2)//scale
        exact = sum(Fraction(u,p) for u,p in zip(weights,ps))
        assert abs(exact-Fraction(estimate,scale)) < Fraction(1,8)
        assert exact-rounded == Fraction(c,modulus)
        accum = sum(u*(modulus//p%target) for u,p in zip(weights,ps))
        assert (accum-rounded*(modulus%target))%target == c%target
    print("Signed CRT: 36 tests, including both signs near the rounding budget")


if __name__ == '__main__':
    ordinary_representatives()
    implicit()
    stream_crt()
