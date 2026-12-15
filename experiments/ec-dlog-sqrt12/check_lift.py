#!/usr/bin/env python3
"""Small exact check of clearing rational shell weights before reduction.

The ring for d levels is (Z/3^(d+1))[u]/(u^5-u-1).  We recover in
F_243[t]/(t^3) the signed sum of t^binom(y,2) V(t)^x C^y over TARGETS.
Modulo 3 we use V=(1+u)(1+t+t^2), C=1+u^2.  The integral lifts
add 3u^2+3u^3t+3u^4t^2 to V and 3u to C.  Each pair of redundant
coordinates shares the shell weight for A=2, B=5 and h=2.  Multiplying
the three nonzero rational weights 1, -15, 1/3 by 3 clears a level.
This checks a finite example and makes no asymptotic claim.

Run with python3 check_lift.py and no third-party packages.
"""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt

P = 3
B = 5
K = 2
SHIFT = 9
TARGETS = ((-2, 0), (1, 1), (0, -1), (3, 2), (-3, 1))
SCALED_WEIGHTS = {0: 3, 2: -45, 66: 1}
ZERO = (0, 0, 0, 0, 0)
ONE = (1, 0, 0, 0, 0)


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def verify_extension():
    # A reducible quintic has a monic factor of degree one or two.
    for d in (1, 2):
        for lower in product(range(P), repeat=d):
            r = [-1, -1, 0, 0, 0, 1]
            for j in range(5, d - 1, -1):
                for i, a in enumerate(lower):
                    r[j - d + i] -= r[j] * a
            check(any(c % P for c in r[:d]), "reducible quintic")


class Ring:
    """Power-basis arithmetic with u^5 = u+1."""

    def __init__(self, modulus):
        self.modulus = modulus

    def reduce(self, a):
        return tuple(x % self.modulus for x in a)

    def add(self, a, b):
        m = self.modulus
        return tuple((x + y) % m for x, y in zip(a, b))

    def sub(self, a, b):
        m = self.modulus
        return tuple((x - y) % m for x, y in zip(a, b))

    def scale(self, a, k):
        return tuple(x * k % self.modulus for x in a)

    def mul(self, a, b):
        m = self.modulus
        a0, a1, a2, a3, a4 = a
        b0, b1, b2, b3, b4 = b
        c5 = a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
        c6 = a2 * b4 + a3 * b3 + a4 * b2
        c7 = a3 * b4 + a4 * b3
        c8 = a4 * b4
        return (
            (a0 * b0 + c5) % m,
            (a0 * b1 + a1 * b0 + c5 + c6) % m,
            (a0 * b2 + a1 * b1 + a2 * b0 + c6 + c7) % m,
            (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + c7 + c8) % m,
            (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + c8) % m,
        )

    def power(self, a, n):
        if n < 0:
            return self.power(self.inv(a), -n)
        result = ONE
        while n:
            if n % 2:
                result = self.mul(result, a)
            a = self.mul(a, a)
            n //= 2
        return result

    def inv(self, a):
        check(any(x % P for x in a), "attempt to invert a nonunit")
        # b is an inverse modulo 3.  The error r has r^3=0 here.
        b = self.power(a, P**5 - 2)
        r = self.sub(ONE, self.mul(a, b))
        b = self.mul(b, self.add(ONE, self.add(r, self.mul(r, r))))
        check(self.mul(a, b) == ONE, "inverse lift failed")
        return b

    def evaluate(self, coefficients, x):
        s = ZERO
        for c in reversed(coefficients):
            s = self.add(self.mul(s, x), c)
        return s

    def series_mul(self, a, b):
        c = [ZERO] * (K + 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b[: K + 1 - i]):
                c[i + j] = self.add(c[i + j], self.mul(x, y))
        return c

    def series_pow(self, a, n):
        if n < 0:
            z = [self.inv(a[0])]
            for j in range(1, K + 1):
                s = ZERO
                for i in range(1, j + 1):
                    s = self.add(s, self.mul(a[i], z[j - i]))
                z.append(self.scale(self.mul(z[0], s), -1))
            check(self.series_mul(a, z) == [ONE] + [ZERO] * K, "series inverse")
            return self.series_pow(z, -n)
        result = [ONE] + [ZERO] * K
        while n:
            if n % 2:
                result = self.series_mul(result, a)
            a = self.series_mul(a, a)
            n //= 2
        return result


def shell_table():
    table = defaultdict(list)
    counts = defaultdict(Counter)
    r = isqrt(66)
    for v, w, a, b in product(range(-r, r + 1), repeat=4):
        j = v * v + w * w + a * a + b * b
        if j in SCALED_WEIGHTS:
            label = ((v + 2 * w) % B, (a + 2 * b) % B)
            table[label].append((v, w, a, b, SCALED_WEIGHTS[j]))
            counts[label][j] += 1
    for label in product(range(B), repeat=2):
        row = counts[label]
        triple = tuple(row[j] for j in (0, 2, 66))
        expected = (1, 0, 0) if label == (0, 0) else (0, 1, 48)
        check(triple == expected, "shell counts")
        check(sum(z[-1] for z in table[label]) == 3, "common denominator")
    return table


def representations(table, depth, x, y):
    if depth == 0:
        check(x * x + y * y <= 50, "top ball")
        yield (x,), (y,), 1
        return
    for v, w, a, b, weight in table[x % B, y % B]:
        rx, ry = x - v - 2 * w, y - a - 2 * b
        check(rx % B == ry % B == 0, "nonintegral carry")
        for xs, ys, wt in representations(table, depth - 1, rx // B, ry // B):
            yield (v, w) + xs, (a, b) + ys, weight * wt


def nodes(count):
    check(count < P**5, "insufficient interpolation nodes")
    return [tuple(i // P**j % P for j in range(5)) for i in range(1, count + 1)]


def interpolate(ring, xs, values):
    """Interpolate two ordinary polynomials in the same lifted node grid."""
    product_poly = [ONE]
    for x in xs:
        updated = [ZERO] + product_poly
        for i, c in enumerate(product_poly):
            updated[i] = ring.sub(updated[i], ring.mul(c, x))
        product_poly = updated
    answers = [[ZERO] * len(xs) for _ in range(2)]
    for x, row in zip(xs, values):
        q = [ZERO] * len(xs)
        q[-1] = ONE
        for i in range(len(xs) - 2, -1, -1):
            q[i] = ring.add(product_poly[i + 1], ring.mul(x, q[i + 1]))
        check(ring.add(product_poly[0], ring.mul(x, q[0])) == ZERO, "node root")
        normalizer = ring.inv(ring.evaluate(q, x))
        for answer, y in zip(answers, row):
            scale = ring.mul(y, normalizer)
            for i, c in enumerate(q):
                answer[i] = ring.add(answer[i], ring.mul(scale, c))
    return answers


def sign(x, y):
    return 1 if (x + y) % 2 == 0 else -1


def triangular(y):
    return y * (y - 1) // 2


def direct(ring, v, c):
    result = [ZERO] * (K + 1)
    for x, y in TARGETS:
        z = ring.series_pow(v, x)
        w = ring.scale(ring.power(c, y), sign(x, y))
        e = triangular(y)
        for i in range(K + 1 - e):
            result[i + e] = ring.add(result[i + e], ring.mul(w, z[i]))
    return result


def field_reference():
    """Use a separate polynomial product and the binomial formula modulo t^3."""

    def multiply(a, b):
        r = [0] * 9
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        for j in range(8, 4, -1):
            r[j - 5] += r[j]
            r[j - 4] += r[j]
        return tuple(x % 3 for x in r[:5])

    # V = (1+u)/(1-t) through degree two.  The coefficients of
    # (1-t)^(-x) are 1, x, x(x+1)/2, including for negative x.
    out = [[0] * 5 for _ in range(3)]
    for x, y in TARGETS:
        base = (1, 0, 0, 0, 0)
        for _ in range(x % 242):
            base = multiply(base, (1, 1, 0, 0, 0))
        for _ in range(y % 242):
            base = multiply(base, (1, 0, 1, 0, 0))
        for i, a in enumerate((1, x, x * (x + 1) // 2)):
            j = i + y * (y - 1) // 2
            if j < 3:
                for k in range(5):
                    out[j][k] += (-1) ** ((x + y) % 2) * a * base[k]
    return [tuple(c % 3 for c in row) for row in out]


def powers_for_node(ring, ordinary, node):
    # The ordinary representatives U and U' may be nonunits at the node.
    # They are never inverted here.  Each exponent is strictly positive.
    shifted = []
    for pos, neg in ordinary:
        a, b = ring.evaluate(pos, node), ring.evaluate(neg, node)
        row = [ZERO, ring.mul(a, ring.power(b, SHIFT))]
        for _ in range(2, 2 * SHIFT):
            row.append(ring.mul(row[-1], a))
        shifted.append(row)
    return shifted


def shifted_value(ring, powers, digits):
    z = ONE
    for row, digit in zip(powers, digits):
        z = ring.mul(z, row[SHIFT + digit])
    return z


def divide_low(series, denominator):
    for c in series[: K + 1]:
        check(all(x % denominator == 0 for x in c), "indivisible low coefficient")
    return [tuple((x // denominator) % P for x in c) for c in series[: K + 1]]


def exercise(table, depth):
    denominator = 3**depth
    ring, field = Ring(P * denominator), Ring(P)
    # The same lifts of V and C are used for every digit representation.
    v = [ring.reduce(c) for c in ((1, 1, 3, 0, 0), (1, 1, 0, 3, 0), (1, 1, 0, 0, 3))]
    c = ring.reduce((1, 3, 1, 0, 0))
    reference = field_reference()
    lifted = direct(ring, v, c)
    check([field.reduce(z) for z in lifted] == reference, "direct lift")
    coefficients = tuple(a * B**j for j in range(depth) for a in (1, 2))
    coefficients += (B**depth,)

    def ordinary_powers(base):
        return [(ring.series_pow(base, a), ring.series_pow(base, -a)) for a in coefficients]

    ordinary = ordinary_powers(v)
    bad_v = v.copy()
    bad_v[0] = ring.add(v[0], ring.scale(ONE, denominator))
    wrong = ordinary_powers(bad_v)
    check(field.reduce(v[0]) == field.reduce(bad_v[0]), "bad lift reduction")
    nonunit = ring.evaluate(ordinary[0][0], ONE)
    check(nonunit != ZERO and field.reduce(nonunit) == ZERO, "nonzero nonunit example")

    # C has t-degree zero, so all of its shifted factors can be evaluated once.
    c_powers = powers_for_node(ring, ordinary_powers([c, ZERO, ZERO]), ONE)
    terms = defaultdict(lambda: ZERO)
    row_count = degree = 0
    changed = None
    for x, y in TARGETS:
        mass = 0
        for xs, ys, weight in representations(table, depth, x, y):
            check(sum(a * b for a, b in zip(xs, coefficients)) == x, "first label")
            check(sum(a * b for a, b in zip(ys, coefficients)) == y, "second label")
            check(max(map(abs, xs + ys)) < SHIFT, "nonpositive shifted exponent")
            mass += weight
            row_count += 1
            exponent = triangular(y)
            degree = max(degree, exponent + K * sum(2 * SHIFT + i for i in xs))
            factor = shifted_value(ring, c_powers, ys)
            check(factor == ring.power(c, y), "constant powers")
            factor = ring.scale(factor, weight * sign(x, y))
            key = (xs, exponent)
            terms[key] = ring.add(terms[key], factor)
            if changed is None and x == -2 and y == 0 and weight == 1:
                changed = (xs, factor)
        check(mass == denominator, "multiple-level denominator")
    check(changed is not None, "missing negative control")
    terms = [(xs, e, w) for (xs, e), w in terms.items() if w != ZERO]

    def sample(node):
        powers = powers_for_node(ring, ordinary, node)
        total = ZERO
        for xs, exponent, factor in terms:
            term = shifted_value(ring, powers, xs)
            term = ring.mul(term, ring.power(node, exponent))
            total = ring.add(total, ring.mul(factor, term))
        # Replace V by a congruent lift in just one representation of one label.
        xs, factor = changed
        bad_powers = powers_for_node(ring, wrong, node)
        difference = ring.sub(shifted_value(ring, bad_powers, xs), shifted_value(ring, powers, xs))
        return total, ring.add(total, ring.mul(factor, difference))

    grid = nodes(degree + 2)
    samples = [sample(x) for x in grid]
    early = [i for i, (z, _) in enumerate(samples[:-1]) if any(a % denominator for a in z)]
    check(early, "negative control did not expose premature division")
    good, bad = interpolate(ring, grid[:-1], samples[:-1])
    for poly, y in zip((good, bad), samples[-1]):
        check(ring.evaluate(poly, grid[-1]) == y, "held-out interpolation node")
    check(good[: K + 1] == [ring.scale(a, denominator) for a in lifted], "scaled lift")
    result = divide_low(good, denominator)
    incorrect = divide_low(bad, denominator)
    check(result == reference, "field reconstruction")
    check(incorrect != reference, "negative control did not expose inconsistent lift")
    i = early[0]
    print(
        f"levels={depth} D={denominator} modulus={ring.modulus} rows={row_count}"
        f" nodes={degree + 1} plus one held out"
    )
    print(f"  recovered={result}")
    print(f"  V(1)={nonunit} is a nonzero nonunit")
    print(f"  {len(early)} indivisible node values, e.g. lambda={grid[i]}, H={samples[i][0]}")
    print(f"  inconsistent lift gives {incorrect}")


def main():
    verify_extension()
    table = shell_table()
    print("Verified shell counts at all 25 labels and irreducibility of u^5-u-1.")
    for depth in (1, 2):
        exercise(table, depth)
    print("PASS. Both exact comparisons and both negative controls succeeded.")


if __name__ == "__main__":
    main()
