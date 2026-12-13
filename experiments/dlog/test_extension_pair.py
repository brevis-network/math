"""Compare extension-field signed queries to independent field power tables.

The optional command line takes a field size, for example
    python3 test_extension_pair.py --field 4
It checks all unit pairs in that small field using the real solver.
"""

from collections import Counter
from itertools import product
from math import isqrt
import sys
import unittest

from extension_pair import ExtensionPair, shape_for
from test_extension import FIELDS, field_power_table, units


def literal_count(table, base, center, k, N, h):
    n = isqrt(N)
    return sum(table[(center+sum(x*base**i for i, x in enumerate(xs))) % len(table)] == h
               for xs in product(range(-n, n+1), repeat=k)
               if sum(x*x for x in xs) <= N)


def check(p, rule, g, h, integer=False):
    solver = ExtensionPair(p, rule, g, h, integer=integer)
    table = field_power_table(p, rule, g)
    result = solver.solve()
    expected = table.index(h) if h in table else None
    assert result == expected, (p, g, h, expected, result)
    for center, k, N, target, value in solver.trace:
        actual = literal_count(table, solver.shape.base, center, k, N, target)
        assert actual == value, (p, g, h, center, k, N, target, actual, value)
    solver.stats["cases"] += 1
    solver.stats["soluble"] += result is not None
    solver.stats["checked_balls"] += len(solver.trace)
    return solver.stats


class ExtensionPairTests(unittest.TestCase):
    def test_four(self):
        stats = check(2, (1, 1), (0, 1), (1, 1))
        self.assertEqual(stats["negative_witness"], 1)
        self.assertGreater(stats["theta"], 0)
        self.assertGreater(stats["interpolation_nodes"], 0)
        self.assertGreater(stats["nodes"], 0)
        self.assertFalse(stats["paired_boxes"])
        self.assertEqual(check(2, (1, 1), (1, 0), (0, 1))["soluble"], 0)

    def test_signed_order_search(self):
        # Isolate witness recovery beyond the direct small-order test.
        for p, rule, g in [(5, (2, 0), (1, 2)), (3, (1, 1, 0), (0, 0, 2))]:
            q = p**len(rule)
            table = field_power_table(p, rule, g)
            self.assertEqual(len(set(table)), q-1)
            shape = shape_for(q)
            self.assertGreater(q-1, 4*shape.a*shape.base)
            for i, h in enumerate(table):
                solver = ExtensionPair(p, rule, g, h)
                solver.query = lambda c, k, n, z: literal_count(table, shape.base, c, k, n, z)
                self.assertEqual(solver.order(), q-1)
                self.assertEqual(solver.solve(), i)

    def test_shapes(self):
        for q in [4, 7, 8, 16, 27, 2**82, 3**70]:
            shape = shape_for(q)
            self.assertEqual(shape.digits % 2, 0)
            self.assertLessEqual(shape.digits, (q-1).bit_length())
            if q < 100:
                shape.check(q)


def all_inputs(q):
    if q not in (4, 8, 9):
        raise ValueError("choose 4, 8 or 9")
    p, rule = next((p, m) for p, m in FIELDS if p**len(m) == q)
    stats = Counter()
    peak = 0
    for g, h in product(units(p, rule), repeat=2):
        result = check(p, rule, g, h)
        peak = max(peak, result.pop("largest_precision", 0))
        stats.update(result)
    stats["largest_precision"] = peak
    assert stats["cases"] == (q-1)**2
    print("q", q, "paired solver, short filter", dict(sorted(stats.items())))


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--field":
        all_inputs(int(sys.argv[2]))
    else:
        unittest.main()
