"""Regression checks for block multipliers and streamed signed CRT."""

from collections import Counter
from itertools import product
import unittest

from audit_block import LiteralBlock, exact_product
from audit_root import Literal, remainder, terms
from extension import one
from extension_block import (BlockLog, BlockPrefixLog, blocks, multiplier,
                             parameters, recover)
from test_extension import field_power_table, literal_scalar, units


class BlockTests(unittest.TestCase):
    def test_repeated_root_and_negative_nonconstant_coordinate(self):
        solver = Literal(2, (1, 1), (0, 1), (1, 1))
        data = solver.data(1, 1, 1, solver.h)
        boxes = tuple(((0, 3),)+box for box in solver.boxes)
        s = parameters(4, solver.rule, data, boxes, 512, 0)
        groups = tuple(blocks(2, data.bases(), s))
        self.assertGreater(len(groups), 1)
        # Y^2-Y-1 has the double root 3 modulo 5.
        self.assertIn((5, 3), groups[0].places)
        self.assertEqual((2*3-1) % 5, 0)
        a = one(2)
        for group in groups:
            a = exact_product(a, group.vector, s.rule)
        z = remainder(data.bases(), s.rule, terms(solver.boxes, 1, 1, 1))
        c = exact_product(a, z, s.rule)
        self.assertEqual((a[0] % 2, a[1] % 2), (0, 1))
        self.assertLess(c[1], 0)
        stats = Counter()

        def scalar(point, r):
            return solver.prime_residue(point, 1, 1, r)

        result = recover(2, 4, data, s, scalar, stats)
        self.assertEqual(result, 1)
        self.assertEqual(result, solver.query(1, 1, 1, solver.h))
        self.assertEqual(stats["nonconstant_coordinates"], 1)
        points = sum(len(group.places) for group in groups)
        self.assertEqual(stats["root_evaluations"], points)
        self.assertEqual(stats["lll_calls"], (points+1)*len(groups))

    def test_no_scalar_calls_for_incomplete_schedule(self):
        solver = Literal(2, (1, 1), (0, 1), (1, 1))
        data = solver.data(1, 1, 1, solver.h)
        boxes = tuple(((0, 3),)+box for box in solver.boxes)
        s = parameters(4, solver.rule, data, boxes, 8, 0)
        with self.assertRaisesRegex(ArithmeticError, "insufficient complete blocks"):
            recover(2, 4, data, s, self.fail, Counter())
        with self.assertRaisesRegex(ArithmeticError, "not a root"):
            multiplier(2, solver.rule, ((5, 2),))

    def test_all_nonzero_pairs_in_four(self):
        rule = (1, 1)
        for g, h in product(units(2, rule), repeat=2):
            table = field_power_table(2, rule, g)
            expected = table.index(h) if h in table else None
            with self.subTest(g=g, h=h):
                solver = LiteralBlock(2, rule, g, h)
                self.assertEqual(solver.solve(), expected)
                self.assertEqual(Literal(2, rule, g, h).solve(), expected)
                self.assertEqual(solver.stats["literal_evals"], solver.stats["root_evaluations"])

    def test_prefix_wrap_and_nonzero_shift(self):
        unit = one(2)
        solver = BlockPrefixLog(2, (1, 1), unit, unit, scalar=literal_scalar)
        self.assertEqual([solver.prefix(u) for u in range(4)], list(range(4)))
        solver = BlockPrefixLog(2, (1, 1), (0, 1), (1, 1), scalar=literal_scalar)
        self.assertEqual(solver.solve(), 2)
        self.assertGreater(solver.stats["shifted"], 0)
        self.assertEqual(BlockPrefixLog(2, (0,), (1,), (1,)).solve(), 0)

    def test_paired_scalar_and_signed_witness(self):
        solver = BlockLog(2, (1, 1), (0, 1), (1, 1))
        self.assertEqual(solver.solve(), 2)
        self.assertEqual(solver.stats["negative_witness"], 1)
        self.assertGreater(solver.stats["theta"], 0)
        self.assertEqual(solver.stats["root_evaluations"], solver.stats["auxiliary_primes"])


if __name__ == "__main__":
    unittest.main()
