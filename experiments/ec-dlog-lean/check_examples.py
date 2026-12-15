#!/usr/bin/env python3
"""Check the seven fixed examples by enumeration and affine arithmetic."""

from functools import cache
from itertools import accumulate, product
from math import prod


# Ascending coefficients. An integer in an input row means a constant.
# Columns are name, p, modulus, (a1,a2,a3,a4,a6), P, Q, then the checks
# (#E, order of P, least logarithm, input bit length, output word).
CASES = (
    ("shortest", 2, (0, 1), (0, 0, 1, 0, 0), None, None,
     (3, 1, 0, 70, "010000")),
    ("noSolution", 2, (0, 1), (0, 0, 1, 0, 0), None, (0, 0),
     (3, 1, None, 82, "00")),
    ("binary", 2, (0, 1), (1, 0, 1, 0, 1), (1, 0), (1, 0),
     (2, 2, 1, 102, "01110000")),
    ("anomalous", 5, (0, 1), (0, 0, 0, 3, 2), (1, 1), (2, 4),
     (5, 5, 3, 116, "0111110000")),
    ("power25", 5, (2, 0, 1), (0, 0, 0, 2, (0, 1)), (1, (4, 2)), (4, (2, 4)),
     (25, 25, 18, 172, "0110111010110000")),
    ("mixed30", 3, (1, 2, 0, 1), (0, 1, 0, 0, (0, 0, 1)),
     ((1, 1, 1), (2, 2, 1)), ((0, 2, 2), (1, 0, 2)),
     (30, 30, 23, 212, "0111111110110000")),
    ("F47", 47, (0, 1), (44, 33, 28, 0, 0), (0, 0), (26, 43),
     (53, 53, 17, 156, "0111101010110000")),
)


def check(name, actual, expected):
    if actual != expected:
        raise AssertionError(f"{name}: got {actual!r}, expected {expected!r}")


def number(n):
    return "".join("1" + str((n >> i) & 1) for i in range(n.bit_length())) + "00"


def pair(left, right):
    return "01" + left + right


def sequence(words, tail):
    for word in reversed(list(words)):
        tail = pair(word, tail)
    return tail


def residues(coeffs):
    return sequence(map(number, coeffs), number(0))


def input_word(p, modulus, curve, base, target):
    def point(t):
        return number(0) if t is None else pair(residues(t[0]), residues(t[1]))

    field = pair(number(p), residues(modulus))
    equation = sequence(map(residues, curve[:-1]), residues(curve[-1]))
    return pair(field, pair(equation, pair(point(base), point(target))))


def output_word(index):
    return number(0) if index is None else pair(number(index), number(0))


def check_curve(name, p, modulus, raw_curve, raw_base, raw_target, expected):
    """Use tuple representatives in F_p[Z]/(modulus), with None for infinity."""
    h = len(modulus) - 1
    check(name + " monic", modulus[-1], 1)
    field = list(product(range(p), repeat=h))

    def element(x):
        v = (x % p,) + (0,) * (h - 1) if isinstance(x, int) else x
        check(name + " coefficient range", v in field, True)
        return v

    def point(t):
        return None if t is None else tuple(map(element, t))

    def add(*terms):
        return tuple(sum(column) % p for column in zip(*terms))

    def sub(x, y):
        return tuple((a - b) % p for a, b in zip(x, y))

    def mul(x, y):
        c = [0] * (2*h - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i+j] += a*b
        for i in range(len(c)-1, h-1, -1):
            for j in range(h):
                c[i-h+j] -= c[i] * modulus[j]
        return tuple(a % p for a in c[:h])

    zero, one, two, three = map(element, range(4))
    inverse = {}
    for u in field:
        if u != zero:
            roots = [v for v in field if mul(u, v) == one]
            check(name + " inverse count", len(roots), 1)
            inverse[u] = roots[0]

    curve = tuple(map(element, raw_curve))
    a1, a2, a3, a4, a6 = curve
    base, target = point(raw_base), point(raw_target)

    def on_curve(x, y):
        x2 = mul(x, x)
        left = add(mul(y, y), mul(add(mul(a1, x), a3), y))
        right = add(mul(x2, x), mul(a2, x2), mul(a4, x), a6)
        return left == right

    def plus(left, right):
        if left is None:
            return right
        if right is None:
            return left
        x, y = left
        u, v = right
        if x == u:
            if add(y, v, mul(a1, x), a3) == zero:
                return None
            top = sub(add(mul(three, mul(x, x)), mul(two, mul(a2, x)), a4), mul(a1, y))
            bottom = add(mul(two, y), mul(a1, x), a3)
        else:
            top, bottom = sub(y, v), sub(x, u)
        slope = mul(top, inverse[bottom])
        x3 = sub(add(mul(slope, slope), mul(a1, slope)), add(a2, x, u))
        y3 = sub(mul(slope, sub(x, x3)), add(y, mul(a1, x3), a3))
        return x3, y3

    points = {(x, y) for x in field for y in field if on_curve(x, y)}
    points.add(None)
    check(name + " input points", {base, target} <= points, True)
    # Build the orbit through O up to its first repetition.
    orbit = {}
    current = None
    while current not in orbit:
        check(name + " group law", current in points, True)
        orbit[current] = len(orbit)
        current = plus(current, base)
    check(name + " first return", current, None)
    index = orbit.get(target)
    word = input_word(p, modulus, curve, base, target)
    if name == "shortest":
        check("shortest input", word,
              "0101101100010001110000010101000001010000010111000001010000010000010000")
    actual = len(points), len(orbit), index, len(word), output_word(index)
    check(name, actual, expected)
    answer = "none" if index is None else str(index)
    print(f"{name:<11} {len(field):>2} {len(points):>3} {len(orbit):>5} "
          f"{answer:>4} {len(word):>4}  {output_word(index)}")


def check_f47():
    """Independently evaluate the Ward recurrence and every weight in the example."""
    _, p, _, (r, s, a, _, _), _, (x, y), _ = CASES[-1]
    row0 = (0, 1, a, s*a**2, a**4*(r*s-a))
    row1 = (a*(-y-r*x-a), -x, 1, 1, a*y*pow(x*x, -1, p))

    @cache
    def W(m, k):
        # This is W(k e_1 + m e_2). Split that vector as U+V, with a
        # nonzero seed at U-V, and solve the polarization identity.
        if m == 0 and abs(k) <= 4:
            return ((-1 if k < 0 else 1) * row0[abs(k)]) % p
        if abs(m) == 1 and abs(k) <= 2:
            return (m * row1[2 + m*k]) % p
        i = (m + 1) // 2
        j = k//2 + 1 if m % 2 == 0 else (k + int((m < 0) != (k < 0))) // 2
        u, v = m-i, k-j
        left = W(i, j+1) * W(i, j-1) * W(u, v)**2
        right = W(u, v+1) * W(u, v-1) * W(i, j)**2
        return (left-right) * pow(W(i-u, j-v), -1, p) % p

    def weight(i):
        # 53 = 3 + 0*5 + 2*25. Split the even digit into two odd steps.
        cuts = (0, 3, 28, 53)

        def shifted(t, offset=0):
            return W(-t, t*i + offset)

        center = shifted(1)
        X = -shifted(1, 1) * shifted(1, -1)
        squares = [shifted(t, 1)**2 for t in cuts]
        total = 0
        for j, (u, v) in enumerate(zip(cuts, cuts[1:])):
            step = v-u
            if center:
                quotient = shifted(step) * pow(center, -1, p)
            else:
                quotient = step * pow(X, (step*step-1)//2, p)
            total += quotient * shifted(u+v, 2) * prod(squares[:j] + squares[j+2:])
        return total % p

    check("period zeros", [i for i in range(54) if W(0, i) == 0], [0, 53])
    check("target zeros", [i for i in range(54) if W(-1, i) == 0], [17])
    weights = [weight(i) for i in range(53)]
    prefix = list(accumulate(weights, lambda u, v: (u+v) % p, initial=0))
    check("weights", [(i, w) for i, w in enumerate(weights) if w], [(17, 9)])
    check("prefix", prefix, [0]*18 + [9]*36)
    positions = (0, 1, 16, 17, 18, 52)
    print("\nF47, m=53, B=5, d=3")
    rows = (
        ("i or N", positions),
        ("weight", [weights[i] for i in positions]),
        ("prefix", [prefix[n] for n in positions]),
    )
    for label, values in rows:
        print(f"{label:<7}" + "".join(f"{v:>4}" for v in values))


def main():
    print("example      q  #E  ordP  log bits  output")
    for case in CASES:
        check_curve(*case)
    check_f47()


if __name__ == "__main__":
    main()
