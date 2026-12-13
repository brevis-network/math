"""Cross-check the baselines independently of the timing scripts."""

from itertools import product
import random
import unittest

from cases import CASES
from time_classical import all13, bsgs, rho, scan_order, timed


class ComparisonChecks(unittest.TestCase):
    def test_examples(self):
        for c in (*CASES, *all13()):
            c.check()
        self.assertEqual(len(set(all13())), 144)
        self.assertEqual(sum(c.least is not None for c in all13()), 77)

    def test_exhaustive_toy_fields(self):
        rng = random.Random(826)
        total = 0
        for p in range(2, 48):
            if any(p % j == 0 for j in range(2, p)):
                continue
            for g, h in product(range(1, p), repeat=2):
                seq = [pow(g, x, p) for x in range(p-1)]
                q = len(set(seq))
                answer = seq.index(h) if h in seq else None
                self.assertEqual(scan_order(p, g), q)
                self.assertEqual(bsgs(p, g, h), answer)
                for _ in range(10):
                    x, attempts = rho(p, g, h, q, rng)
                    self.assertEqual(x, answer)
                    self.assertEqual(bool(attempts), h != 1 and answer is not None)
                total += 1
        self.assertEqual(total, sum((p-1)**2 for p in (2, 3, 5, 7, 11, 13, 17, 19,
                                                      23, 29, 31, 37, 41, 43, 47)))

    def test_identical_walks(self):
        for c in (*CASES, *all13()):
            r = timed("rho-known", (c,), 5, 18)
            s = timed("rho-scan", (c,), 5, 18)
            for key in ("n", "walks", "walk_cases", "max_walks"):
                self.assertEqual(r[key], s[key])


if __name__ == "__main__":
    unittest.main()
