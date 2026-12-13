"""Regression tests for exact Voronoi preprocessing and the doubling walk."""

from itertools import product
import random
import unittest

from duplication import gram_schmidt, nearest_points
from voronoi import all_nearest, descend, dot, preprocess


def exact_comparisons(large=False):
    rng = random.Random(10907)
    for d, num in ((1, 100), (2, 400), (3, 400), (4, 190), (5, 44), (6, 7), (7, 1)):
        if not large and d > 5:
            return
        count = 0
        for _ in range(num if large else min(14, num)):
            rows = tuple(tuple(rng.randrange(-5, 6) for _ in range(d)) for _ in range(d))
            try:
                gs = gram_schmidt(rows)
            except ValueError:
                continue
            for k in (4, 730):
                shift = tuple(rng.randrange(-k, k+1) for _ in range(d))
                expected = nearest_points(rows, shift, gs)
                actual = all_nearest(rows, shift)
                if expected[:2] != actual[:2]:
                    raise AssertionError((rows, shift, expected, actual))
                count += 1
        rows = tuple(tuple(2*int(i == j) for i in range(d)) for j in range(d))
        best, points, _ = all_nearest(rows, (1,)*d)
        if len(points) != 2**d or best != d:
            raise AssertionError("incomplete nearest-point set")
        yield d, count, len(points)


class VoronoiTests(unittest.TestCase):
    def test_unrelated_integer_matrices(self):
        rows = list(exact_comparisons())
        self.assertEqual(len(rows), 5)
        self.assertGreater(sum(x[1] for x in rows), 60)

    def test_very_large_coordinates(self):
        for n in (17, 205, 1111):
            c = 1 << n
            rows = ((c, 1), (c+1, 1))
            self.assertEqual(all_nearest(rows, (c+5, 1-c))[:2], (0, ((0, 0),)))

    def test_three_dimensional_ties(self):
        rows = ((0, 0, 2), (2, 0, 2), (0, 2, -2))
        nearest = all_nearest(rows, (7, 1, -13))
        self.assertEqual(nearest[1], tuple(product((-1, 1), repeat=3)))

    def test_coset_minima(self):
        rows = ((4, 1), (-1, 4))
        vectors = preprocess(rows)
        for shift in product(range(-4, 5), repeat=2):
            answer, _ = descend(vectors, shift, step=3)
            grid = tuple(tuple(3*x for x in row) for row in rows)
            distance, points, _ = nearest_points(grid, shift, gram_schmidt(grid))
            self.assertEqual(dot(answer, answer), distance)
            self.assertIn(answer, points)

    def test_rectangular_bases(self):
        rows = ((2, 1, 0, 3), (1, -3, 2, 1))
        gs = gram_schmidt(rows)
        for t in range(-9, 10):
            shift = (t, 0, 2, 1-t)
            self.assertEqual(all_nearest(rows, shift)[:2],
                             nearest_points(rows, shift, gs)[:2])

    def test_invalid_input(self):
        with self.assertRaises(ValueError):
            preprocess(((2, 3), (4, 6)))
        with self.assertRaises(ValueError):
            preprocess(((2,), (3,)))
        with self.assertRaises(ValueError):
            descend((), (1, 2), step=0)


if __name__ == "__main__":
    total = 0
    for d, count, size in exact_comparisons(large=True):
        print(f"rank {d}, compared {count}, largest tie exercise {size}")
        total += count
    print(f"{total} exact comparisons passed")
    unittest.main()
