"""Independent finite checks for sections 3--8 of joint-windows.md.

Uses integer weights after clearing the denominator 3 at each level.
Tests the signed/window and analytic identities, not an end-to-end solver.
Run with Python 3 and mpmath.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import factorial, comb
import mpmath as mp


def test_shell():
    counts = defaultdict(Counter)
    weighted = defaultdict(Counter)
    for a, b, c, d in product(range(-8, 9), repeat=4):
        radius = a*a + b*b + c*c + d*d
        if radius > 66:
            continue
        e = (a+2*c, b+2*d)
        row = tuple(j % 5 for j in e)
        counts[row][radius] += 1
        scaled = {0: 3, 2: -45, 66: 1}.get(radius)
        if scaled:
            weighted[row][e] += scaled
    assert len(counts) == 25
    for row, frequencies in counts.items():
        nz = sum(t != 0 for t in row)
        entry = tuple(frequencies[i] for i in (0, 1, 2, 66))
        assert entry == ((1,0,0,0), (0,1,1,48), (0,0,1,48))[nz]
        assert sum(weighted[row].values()) == 3

    @cache
    def visit(y, depth, cap=330):
        if not depth:
            return int(min(y) >= 0)
        ans = 0
        for e, c in weighted[y[0] % 5, y[1] % 5].items():
            w = tuple((x-a)//5 for x,a in zip(y,e))
            assert all(5*w[i]+e[i] == y[i] for i in range(2))
            assert sum(t*t for t in e) <= 330
            for op in product(range(3), repeat=2):
                I = sum(t*t for s,t in zip(op,y) if s)
                if I > cap:
                    continue
                yp = tuple(t if s == 1 else v for s,t,v in zip(op,y,w))
                assert sum(t*t for t in yp) <= cap + sum(t*t for t in w)
                ans += c * (-1)**op.count(2) * visit(yp, depth-1, cap)
        return ans

    total = 0
    for y in product(range(-24,25), repeat=2):
        value = F(visit(y, 2), 9)
        assert value == int(min(y) >= 0)
        total += value
    wrong = F(visit((1,1), 1, 0), 3)
    assert wrong == F(-29,3)
    assert total == 625
    print(f"Exact shells: 25 residue rows, 2401 two-stage queries ({total} positive).")
    print(f"False cap at (1,1) gives {wrong} as expected.")


def freq(t):
    return mp.expjpi(t * 2)


def geometric(j,m):
    return -mp.fsum(mp.expjpi(mp.mpf(j * a)/m) for a in range(m))/(2*m)


def test_frequency():
    mp.mp.dps = 220
    err = max(abs(geometric(j,m)-1/(m*mp.expm1(mp.j*mp.pi*j/m)))
              for m in (7,11,19) for j in (-17,-5,-3,-1,1,3,5,17))
    assert err < mp.mpf('1e-215')
    print("Geometric identity, 24 signed frequencies:", mp.nstr(err, 4))

    R, D, J = 5, 40, 200
    z = [(mp.mpf(1)/3,-mp.mpf(2)/3),(-mp.mpf(5)/8,-mp.mpf(5)/16),
         (mp.mpf(7)/5,mp.mpf(2)/5)]
    values = [[mp.exp(-mp.pi*r*r/(4*D*D))
              * (freq(x*r/(2*D))-freq(y*r/(2*D))) for x,y in z]
              for r in range(1, 2*J, 2)]
    def transform(h):
        a = [(h/mp.expm1(mp.pi*mp.j*r*h) if h else 1/(mp.pi*mp.j*r))
              for r in range(1,2*J,2)]
        return mp.fprod(2*mp.re(mp.fdot(a,col)) for col in zip(*values))

    true_value = mp.fprod((mp.erf(mp.sqrt(mp.pi)*x)-mp.erf(mp.sqrt(mp.pi)*y))/2
                          for x,y in z)
    base = transform(0)
    print(f"Three-window grid R={R}:", mp.nstr(abs(base-true_value), 6))
    assert mp.mpf("2.4e-38") < abs(base-true_value) < mp.mpf('2.6e-38')
    for L, tolerance in [(8,'6e-26'),(16,'4e-45'),(24,'3e-63')]:
        P = [64*J+4*L+j for j in range(L+1)]
        weights = [F((-1)**(L-j)*p**L, factorial(j)*factorial(L-j))
                   for j,p in enumerate(P)]
        assert all(sum(w/p**k for w,p in zip(weights,P)) == int(k == 0)
                   for k in range(L+1))
        out = mp.fsum(w.numerator*transform(1/mp.mpf(p))/w.denominator
                      for p,w in zip(P,weights))
        err = abs(out-base)
        print(f"Common reciprocal extrapolation degree {L}:", mp.nstr(err, 6))
        assert err < mp.mpf(tolerance)


def test_damping():
    # Two dependent affine forms use a single damping parameter.
    L = 96
    mp.mp.dps = 335
    result = []
    base = 128*L
    weights = [(-1)**j*comb(base+j-1,j)*comb(base+L,L-j) for j in range(L+1)]
    assert all(sum(w*(base+j)**k for j,w in enumerate(weights)) == int(k==0)
               for k in range(L+1))
    for z in range(-9, 10):
        x = (mp.mpf(z)+mp.mpf('0.5')) / 12
        y = -2*x+mp.mpf('0.25')
        phi = lambda t: mp.erf(mp.sqrt(mp.pi)*t)/2
        term = (mp.exp(-mp.pi*z*z/19) * freq(mp.mpf(z*z-z)/31)
                * (phi(x)-phi(x-1)) * (phi(y)-phi(y/2)))
        result.append((term, mp.exp(-mp.pi*(x*x+y*y)/(64*L))))
    plain = mp.fsum(z for z,v in result)
    approx = mp.fsum(w*mp.fsum(z*v**(base+j) for z,v in result)
                     for j,w in enumerate(weights))
    err = abs(plain-approx)
    assert err < mp.mpf('1e-22')
    print("Two coupled windows, 97 damping nodes:", mp.nstr(err, 6))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimization to enable all checks.')
    test_shell()
    test_frequency()
    test_damping()
    print("PASS")
