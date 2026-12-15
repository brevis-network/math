"""Exact face recurrences in the integrated Gaussian bound, for fixed data.

Run with sage -python. The arithmetic is over Q(i) and Gaussian integers
modulo a power of 2. No problem instances are read.
"""

from math import factorial, lcm, prod
from itertools import product
from functools import cache
from sage.all import (QQ, ZZ, PolynomialRing, QuadraticField, matrix,
                      vector, identity_matrix)


K = QuadraticField(-1, 'I')
I = K.gen()
C = PolynomialRing(K, ('x', 'y', 'z'))
x, y, z = C.gens()
m = 3
order = 6


def parts(v):
    a, b = K(v).list()
    return QQ(a), QQ(b)


def check_moments(polynomial):
    # Independent direct reference in all three variables.
    expected = []
    for j in range(order+1):
        reference = sum(c / prod(e+1 for e in exps)
                        for exps, c in (polynomial**j).dict().items())
        expected.append(reference/factorial(j))
    free, case = {}, {}
    record = []
    for face in product((-1, 0, 1), repeat=m):
        indices = [j for j in range(m) if face[j] == -1]
        free[face] = indices
        ell = len(indices)
        substitute = [v if i == -1 else i for i,v in zip(face,C.gens())]
        f = C(polynomial(*substitute))
        c = K(f.constant_coefficient())
        if not ell:
            data = [c**j/factorial(j) for j in range(order+m+1)]
            case[face] = ('vertex', data)
            record.extend(data)
            continue
        A = matrix(K,ell,ell,lambda i,j: K(f.derivative(C.gen(indices[i]))
                                              .derivative(C.gen(indices[j])))/2)
        b = vector(K,[f.derivative(C.gen(i)).constant_coefficient() for i in indices])
        signs = [(i,bit) for i in indices for bit in (0,1)]
        n = order + m - ell + 1
        data = {}
        if b in A.column_space():
            # Transpose, not conjugate transpose, for these Q(i) equations.
            v = (2*A).solve_right(b)
            beta = 2*c - sum(v[i]*b[i] for i in range(ell))
            tag = 'image'
            for i,bit in signs:
                coefficient = v[indices.index(i)]
                coefficient = 1 + coefficient if bit else -coefficient
                rows = matrix(K,n,n+1)
                for j in range(n):
                    if j:
                        rows[j] = beta * rows[j-1]
                    rows[j,j] += coefficient
                    rows[j] = rows[j]/(ell+2*j)
                data[i,bit] = rows
        else:
            tag = 'kernel'
            v = next(u for u in A.right_kernel().basis() if u*b != 0)
            v = v/(v*b)
            assert A*v == 0 and v*b == 1
            for i,bit in signs:
                coefficient = v[indices.index(i)]*(2*bit-1)
                rows = matrix(K,n,n+1)
                for j in range(n):
                    rows[j,j+1] = coefficient
                data[i,bit] = rows
        for mat in data.values():
            record.extend(mat.list())
        case[face] = tag,data
    h = max(int(v.denominator().valuation(2)) for a in record for v in parts(a))
    d_in = lcm(*(int(v.denominator()) for a in polynomial.coefficients() for v in parts(a)))
    d_out = d_in**order * factorial(order) * factorial(2*order+1)**m
    scale = 2**h
    # Enough bits for a Taylor integral of modulus <= 2. The examples
    # have modulus <= 2 too; this is checked independently.
    bits = h*(m+1) + d_out.bit_length() + 4
    modulus = 1 << bits

    def modular(v):
        def to_integer(a):
            a = QQ(scale)*a
            n, d = int(a.numerator()), int(a.denominator())
            assert d % 2
            return n*pow(d,-1,modulus) % modulus
        return tuple(to_integer(a) for a in parts(v))

    def add(a,b):
        return ((a[0]+b[0])%modulus, (a[1]+b[1])%modulus)

    def mul(a,b):
        return ((a[0]*b[0]-a[1]*b[1])%modulus,
                (a[0]*b[1]+a[1]*b[0])%modulus)

    @cache
    def face_vector(face):
        tag,data = case[face]
        if tag=='vertex':
            return tuple(modular(v) for v in data)
        n = order+m-len(free[face])+1
        acc = [(0,0)]*n
        for (i,bit),mat in data.items():
            child = list(face)
            child[i] = bit
            other = face_vector(tuple(child))
            for j,k in mat.nonzero_positions():
                acc[j] = add(acc[j],mul(modular(mat[j,k]),other[k]))
        return tuple(acc)

    got = face_vector((-1,)*m)

    def recover(z):
        a,b = (((c*d_out+modulus//2)%modulus)-modulus//2 for c in z)
        return (K(a) + I*b)/(d_out*scale**(m+1))

    assert [recover(t) for t in got] == expected
    total = (0,0)
    for v in got:
        total = add(total,v)
    assert sum(expected).norm() <= 4 and recover(total) == sum(expected)
    counts = [sum(tag == mode for tag,_ in case.values())
              for mode in ('image', 'kernel', 'vertex')]
    return counts, bits


def phase_shift():
    # Verify the cancellation of the external linear term under translation.
    P = matrix(QQ,[[1,2,-1,3],[0,1,5,1]]).transpose()
    dual = P*(P.transpose()*P).inverse()
    projection = dual*P.transpose()
    complement = identity_matrix(QQ,4)-projection
    wt = dual*vector(QQ,[3,-7])
    assert projection*wt == wt
    t0 = vector(QQ,[1,7,11,13])
    xi0 = vector(QQ,[1000003,3333331,-31,6])
    X = complement*t0
    Y = wt-projection*xi0

    def phase(t,xi):
        return xi*(complement*t) + wt*(projection*t)

    for i,j,k in product(range(-3,4), repeat=3):
        alpha = vector(QQ,[QQ(i)/11,QQ(j)/13,0,0])
        gamma = vector(QQ,[0,0,QQ(k)/5,QQ(i+j)/17])
        full = (xi0*alpha + phase(t0-alpha,xi0-gamma)-phase(t0,xi0))
        assert full == -gamma*X - Y*alpha + gamma*(complement*alpha)
    print("Moving-center phase: 343 exact rational checks")


def main():
    examples = [
        -(x+2*y+z-1)**2/7 + I*(x*y-2*z)/11,
        -(x-y)**2/4+I*(x+y)/9-z/3,
        -(x-y+z)**2/5,
        I*(2*x-y+z)/17,
        C(-QQ(3)/7),
    ]
    totals = [0,0,0]
    sizes = []
    for f in examples:
        counts,bits = check_moments(f)
        totals = [x+y for x,y in zip(totals,counts)]
        sizes.append(bits)
    assert all(totals)
    print(f"Cube moments: {len(examples)} polynomials x {order+1} moments, "
          f"faces [image, kernel, vertex] = {totals}, bits {sizes}")
    phase_shift()


if __name__ == '__main__':
    main()
