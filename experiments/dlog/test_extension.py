"""Small finite fields, including counts that wrap in the residue field.

Run with --fields for the larger set of exact interpolation and CRT checks.
Use --gaussian to run the fixed-point Gaussian evaluator on all prefixes
of the nine nonzero input pairs in F_4 and one example in F_8.
"""

from collections import Counter
from itertools import product
from math import prod
import sys
import unittest

from extension import (ExtensionLog, at_point, constant_weight, degree, eval_mod, limits,
                       nodes, one, power, prefix_boxes, primes, residue, times)


FIELDS = (
    (2, (1, 1)),       # X^2 + X + 1
    (2, (1, 1, 0)),    # X^3 + X + 1
    (3, (2, 0)),       # X^2 + 1
    (2, (1, 1, 0, 0)), # X^4 + X + 1
    (5, (2, 0)),       # X^2 - 2
    (3, (1, 1, 0)),    # X^3 - X - 1
)


def units(p, rule):
    return [x for x in product(range(p), repeat=len(rule)) if any(x)]


def literal_scalar(n, data, boxes, r, stats):
    """Direct digit products in F_r, without Fourier or lattice sums."""
    del n, stats
    d, value = len(data.v), 0
    for box in boxes:
        for z in product(*(range(a, b) for a, b in box)):
            x, y = z[:d], z[d:]
            bases = data.bases()
            exps = tuple(i*j for i in x for j in y) + y
            value += prod(pow(a, e, r) for a, e in zip(bases, exps, strict=True))
    return value % r


def literal_polynomial(data, boxes):
    """Unreduced Z with ordinary convolution over the integers."""
    def mul(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return c

    result = []
    d = len(data.v)
    for box in boxes:
        for z in product(*(range(a, b) for a, b in box)):
            x, y = z[:d], z[d:]
            term = [1]
            for a, e in zip(data.bases(), tuple(i*j for i in x for j in y)+y, strict=True):
                for _ in range(e):
                    term = mul(term, a)
            if len(term) > len(result):
                result.extend([0]*(len(term)-len(result)))
            for i, c in enumerate(term):
                result[i] += c
    return result


def field_power_table(p, rule, g):
    """Independent polynomial multiplication and reduction via Horner."""
    m = len(rule)
    a = one(m)
    values = []
    for _ in range(p**m-1):
        values.append(a)
        acc = [0]*m
        for c in reversed(g):
            shift = [0]+acc[:-1]
            acc = [(d+c*y+acc[-1]*r) % p for d, y, r in zip(shift, a, rule, strict=True)]
        a = tuple(acc)
    assert a == one(m)
    return values


class LiftedTest(unittest.TestCase):
    def test_power_projection_and_products(self):
        for p, rule in FIELDS:
            q = p**len(rule)
            vals = units(p, rule)
            rep = {x: power(x, q, rule, q) for x in vals}
            for x in vals:
                self.assertEqual(tuple(c % p for c in rep[x]), x)
                self.assertEqual(power(rep[x], q-1, rule, q), one(len(rule)))
                for y in vals:
                    self.assertEqual(rep[times(x, y, rule, p)], times(rep[x], rep[y], rule, q))

    def test_wrapped_counts(self):
        for p, rule in FIELDS[:3]:
            a = one(len(rule))
            obj = ExtensionLog(p, rule, a, a, scalar=literal_scalar)
            self.assertEqual(obj.prefix(p), p)
            self.assertEqual(obj.prefix(obj.q-1), obj.q-1)
            self.assertEqual(obj.prefix(0), 0)

    def test_constant_coefficient(self):
        for p, rule in FIELDS[:3]:
            vals = units(p, rule)
            s = ExtensionLog(p, rule, vals[0], vals[-1])
            boxes = tuple(a+b for a, b in product(prefix_boxes(s.q-1, s.base, s.d), repeat=2))
            polynomial = literal_polynomial(s.data, boxes)
            k, b = limits(s.data, boxes, rule)
            self.assertLessEqual(degree(polynomial), k)
            for i in range(len(polynomial)-1, len(rule)-1, -1):
                c = polynomial[i]
                for j, a in enumerate(rule):
                    polynomial[i-len(rule)+j] += c*a
            self.assertLessEqual(sum(polynomial[:len(rule)]), 1 << b)
            self.assertTrue(all(c % s.q == 0 for c in polynomial[1:len(rule)]))
            for r in primes(p, s.data.bases(), k, b):
                recovered = residue(s.q.bit_length(), s.data, rule, k, boxes, r,
                                    Counter(), literal_scalar)
                self.assertEqual(recovered, polynomial[0] % r)

    def test_linear_factor_case(self):
        # Degree one is also covered, with arbitrary evaluation nodes.
        for r in (7, 11):
            data = ((2, 1),)
            k = 4
            pts = tuple(nodes(data, k, r))
            self.assertEqual(len(pts), k+1)
            for c in (0, 1, 4):
                for j in range(k+1):
                    ans = sum(constant_weight(t, data, (c,), k, r)*pow(t, j, r) for t in pts)
                    self.assertEqual(ans % r, pow(c, j, r))
        for p in (2, 3, 5, 7):
            for a in range(1, p):
                s = ExtensionLog(p, (0,), (a,), (a,), scalar=literal_scalar)
                self.assertEqual(s.solve(), int(a != 1))

    def test_omitted_zero_roots_and_bad_primes(self):
        data = ((0, 1), (1, 1), (5, 10))
        r = next(primes(3, data, 1, 3))
        self.assertGreaterEqual(r, 7)
        self.assertNotEqual(r, 5)
        pts = tuple(nodes(data, 1, r))
        self.assertNotIn(0, pts)
        self.assertTrue(all(eval_mod(a, v, r) for a in data for v in pts))
        obj = ExtensionLog(2, (1, 1), (0, 1), (1, 1))
        lift = at_point(obj.data, 1, 11)
        self.assertEqual(lift.v, tuple(eval_mod(z, 1, 11) for z in obj.data.v))

    def test_fixed_point(self):
        for g, h, answer in [((0, 1), (1, 1), 2), ((1, 0), (0, 1), None)]:
            s = ExtensionLog(2, (1, 1), g, h)
            self.assertEqual(s.solve(), answer)
            self.assertGreater(s.stats["theta"], 0)
        self.assertEqual(ExtensionLog(2, (1, 1), (1, 0), (1, 0)).prefix(2), 2)


def audit_field(p, rule, gaussian, examples=None):
    vals = units(p, rule)
    stats = Counter()
    cases = examples if examples is not None else product(vals, repeat=2)
    for g, h in cases:
        table = field_power_table(p, rule, g)
        options = {} if gaussian else {"scalar": literal_scalar}
        s = ExtensionLog(p, rule, g, h, **options)
        answer = s.solve()
        assert answer == (table.index(h) if h in table else None), (g, h, answer)
        stats["soluble"] += answer is not None
        for u in range(1, s.q):
            expected = table[:u].count(h)
            assert s.prefix(u) == expected, (g, h, u)
            stats["positive_multiple_of_p"] += expected > 0 and expected % p == 0
            stats["prefixes"] += 1
        stats.update(s.stats)
        stats["cases"] += 1
    mode = "fixed Gaussian" if gaussian else "literal point values"
    print("q", p**len(rule), mode, dict(sorted(stats.items())))


if __name__ == "__main__":
    if sys.argv[1:] == ["--fields"]:
        for p, rule in FIELDS[:3]:
            audit_field(p, rule, False)
    elif sys.argv[1:] == ["--gaussian"]:
        audit_field(*FIELDS[0], True)
        audit_field(*FIELDS[1], True, [((0, 1, 0), (1, 0, 1))])
    else:
        unittest.main()
