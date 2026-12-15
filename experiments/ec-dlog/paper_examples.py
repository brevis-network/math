"""Tiny fixed examples from the English paper. Only the Python standard library is used."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from collections import Counter


def check(test, description):
    if not test:
        raise ArithmeticError(description)


def multiples(p, A, B, base, order):
    """Check the asserted order independently with the chord and tangent rule."""
    x0, y0 = base
    check((y0**2 - x0**3 - A*x0 - B) % p == 0, "point")
    points = [None, base]
    for _ in range(2, order + 1):
        x, y = points[-1]
        if x == x0 and (y + y0) % p == 0:
            points.append(None)
            break
        if x == x0:
            slope = (3*x*x + A) * pow(2*y, -1, p)
        else:
            slope = (y - y0) * pow(x - x0, -1, p)
        X = (slope**2 - x - x0) % p
        points.append((X, (slope*(x-X) - y) % p))
    check(len(points) == order+1 and points[-1] is None, "first return")
    return points[:-1]


def psi(p, A, B, point):
    """Division polynomials on the two short curves in the paper."""
    x, y = point

    @cache
    def value(t):
        if t < 0:
            return -value(-t) % p
        if t < 2:
            return t
        if t == 2:
            return 2*y % p
        if t == 3:
            return (3*x**4 + 6*A*x*x + 12*B*x - A*A) % p
        if t == 4:
            f4 = x**6 + 5*A*x**4 + 20*B*x**3 - 5*A*A*x*x - 4*A*B*x - 8*B*B - A**3
            return 4*y*f4 % p
        k = t//2
        if t % 2:
            return (value(k+2)*value(k)**3 - value(k-1)*value(k+1)**3) % p
        return (value(k)*pow(value(2), -1, p)
                * (value(k+2)*value(k-1)**2 - value(k-2)*value(k+1)**2)) % p

    return value


def weight_table():
    p, A, B, base = 13, 1, 1, (4, 2)
    points = multiples(p, A, B, base, 9)
    W = psi(p, A, B, base)
    cuts = (0, 1, 4, 9)

    def term(i, j):
        b = cuts[j+1] - cuts[j]
        X = (base[0]*W(i)**2 - W(i+1)*W(i-1)) % p
        if points[i % 9] is None:
            C = b * pow(X, (b*b-1)//2, p)
        else:
            C = psi(p, A, B, points[i % 9])(b) * pow(W(i), b*b-1, p)
        check((C*W(i)-W(b*i)) % p == 0, "composition")
        factors = (W(a*i+1)**2 for h, a in enumerate(cuts) if h not in (j, j+1))
        return C*W((cuts[j]+cuts[j+1])*i+2)*prod(factors) % p

    table = []
    for i in range(-18, 19):
        row = tuple(term(i, j) for j in range(3))
        total = sum(row) % p
        check(bool(total) == (i % 9 == 0), "support of the weight")
        if i in (0, 1, 8, 9):
            table.append((i, *row, total))
    check(W(9) == 0, "zero intermediate factor")
    check(table == [(0, 4, 12, 7, 10), (1, 12, 9, 5, 0),
                    (8, 9, 4, 0, 0), (9, 12, 10, 8, 4)], "printed table")
    print("F_13, i and the three terms followed by the total")
    for row in table:
        print(*row)
    return table


def reflection():
    p, A, B, base = 47, 5, 8, (0, 14)
    order, M = 53, 901
    multiples(p, A, B, base, order)
    W = psi(p, A, B, base)
    a = W(M+1)
    b = W(M+2)*pow(W(2)*a, -1, p) % p
    gamma = a * pow(b, -(M+1)//2, p) % p
    check(M == order * 17 and (30**2+1) % order == 0 and 4*order <= 901, "bound")
    # For a=(1,30) the first label must be O. Keep the second label as
    # either O or a formal root e. Its polynomial has degree at most two,
    # so the three coefficients test all roots, even over an extension.
    for first, second in [(0, 0), (30, -1)]:
        totals = [0, 0, 0, 0]
        for j in range(M):
            t = 30*j + second
            v = W(t)**2 % p
            X = (base[0]*v - W(t-1)*W(t+1)) % p
            weight = pow(gamma, -4*j*j, p) * W(2*(j+first))
            values = (W(2*t), X*X-A*v*v, -2*X*v, -2*v*v)
            totals = [(old + weight*x) % p for old, x in zip(totals, values)]
        check(totals == [0]*4, "reflection at a short point")
        print(f"F_47, shift {(first,second)}, O and the three polynomial coefficients", *totals)


def common_weights():
    counts = Counter()
    for x, y, v, w in product(range(-8, 9), repeat=4):
        j = x*x+y*y+v*v+w*w
        if j in (0, 2, 66):
            counts[(x+2*v) % 5, (y+2*w) % 5, j] += 1
    for x, y in product(range(5), repeat=2):
        total = counts[x, y, 0]-15*counts[x, y, 2]+Fraction(counts[x, y, 66], 3)
        check(total == 1, "common weights on 25 residues")
    print("T=5, 25 residue pairs with total weight 1")


def main():
    weight_table()
    reflection()
    common_weights()
    print("PASS")


if __name__ == "__main__":
    main()
