"""Exhaustive checks of split kernel bases on small integer matrices."""

import gc
from itertools import product
from math import gcd, prod
from pathlib import Path
from random import Random
import sys
from weakref import ref

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.columns import _basis, split_kernel
from reference.kernel import Kernel


def _apply(rows, x, d):
    return [sum(a * b for a, b in zip(row, x, strict=True)) % d for row in rows]


def _span(columns, length, d):
    image = {(0,) * length}
    for col in columns:
        image = {tuple((a + t * b) % d for a, b in zip(x, col, strict=True))
                 for x in image for t in range(d)}
    # Every choice of coefficients has to give a different vector.
    assert len(image) == d ** len(columns)
    return image


def _support(moduli, modulus):
    covered = 1
    for d in moduli:
        assert d > 1 and modulus % d == 0 and gcd(d, covered) == 1
        covered *= d
    # Strip the prime support by repeated gcds, independently of the split.
    while modulus > 1:
        g = gcd(covered, modulus)
        assert g > 1
        modulus //= g


def _check(columns, scalar_count, rows, modulus):
    saved = [col.copy() for col in columns]
    length = scalar_count + len(columns)
    transfer = [[0] * scalar_count + list(row) for row in zip(*columns)]

    def action(x, d):
        assert len(x) == length and modulus % d == 0
        assert all(0 <= a < d for a in x)
        assert not any(_apply(transfer, x, d))
        return _apply(rows, x, d)

    branches = list(split_kernel(columns, scalar_count, action, modulus))
    assert columns == saved
    _support((d for d, _ in branches), modulus)
    for d, kernel in branches:
        assert all(len(x) == length and all(0 <= a < d for a in x) for x in kernel)
        expected = {x for x in product(range(d), repeat=length)
                    if not any(_apply(transfer + rows, x, d))}
        assert _span(kernel, length, d) == expected
        if len(columns) == 2 and not rows and not scalar_count:
            (a, b), (c, e) = columns
            assert (a * e - b * c) % d ** len(kernel) == 0
    return {d: len(kernel) for d, kernel in branches}


def _split_tests():
    # Both stages split. The first keeps 12 and 175 out of 12600. The
    # second reduces these to four distinct primes with different nullities.
    assert _check([[12, 0], [0, 0]], 1, [[10, 0, 0]], 2**3 * 3**2 * 5**2 * 7) == {
        2: 3, 3: 2, 5: 2, 7: 1}
    # Two nonunits in a single leaf. The second observation must be read
    # even though the first already produced a pivot on one branch.
    assert _check([[12, 2], [0, 0]], 0, [], 2**5 * 3**3 * 5) == {2: 2, 3: 1, 5: 1}
    assert _check([[9]], 0, [], 3**200) == {9: 1}
    assert _check([[1]], 1, [[-6, 1]], 2**80 * 3**50 * 5**2) == {6: 1, 25: 0}
    assert _check([[1, 3], [-2, -6]], 0, [], 12) == {12: 1}
    assert _check([], 0, [], 15) == {15: 0}
    assert _check([], 2, [], 1) == {}
    for columns, scalars, modulus in (([[1, 2]], 1, 3), ([], -1, 3), ([], 0, 0)):
        try:
            list(split_kernel(columns, scalars, lambda x, d: [], modulus))
        except ValueError:
            continue
        raise AssertionError("invalid module accepted")


def _continuation_test():
    calls = []
    observations = []

    class Values(list):
        """An action result whose lifetime can be observed by a weak reference."""

    def action(x, d):
        calls.append((x, d))
        values = Values([(x[1] - 2 * x[3]) % d, 12 * x[3] % d, 5 * x[3] % d])
        observations.append(ref(values))
        return values

    # The first scalar is already in the kernel when the last leaf splits.
    # Neither child should rerun this prefix or the splitting observation.
    columns = [[0, 0], [0, 0]]
    branches = split_kernel(columns, 2, action, 360)
    first = next(branches)
    # Suspended branches must not keep the full observation matrix alive.
    gc.collect()
    assert observations and all(reference() is None for reference in observations)
    answers = [first, *branches]
    assert {d for d, _ in answers} == {5, 12}
    for d, kernel in answers:
        assert kernel == [[1, 0, 0, 0], [0, 0, 1, 0]]
    assert [d for x, d in calls if x[0]] == [360]
    assert [d for x, d in calls if x == [0, 2, 0, 1]] == [360]


def _block_tests(rng):
    # Four independent columns spanning a proper submodule. Check the
    # normalized pivot block too, including the update of the left half.
    family = [[int(i == j) for i in range(4)] + [2 * j - 1] for j in range(4)]
    count = 0
    for modulus in (4, 5, 6, 9):
        for _ in range(4):
            rows = [[rng.randrange(-9, 10) for _ in range(5)] for _ in range(3)]
            branches = list(_basis(family, lambda x, d: _apply(rows, x, d), modulus))
            _support((d for d, *_ in branches), modulus)
            for d, pivots, indices, null in branches:
                assert len(pivots) == len(indices) == len(set(indices))
                assert len(pivots) + len(null) == len(family)
                for i, x in enumerate(pivots):
                    y = _apply(rows, x, d)
                    assert [y[j] for j in indices] == [int(i == k) for k in range(len(indices))]
                assert all(not any(_apply(rows, x, d)) for x in null)
                assert _span(pivots + null, 5, d) == _span(family, 5, d)
                count += 1
    return count


def _large_tests():
    """Check larger powers via the independent row solver's index formula."""
    rng = Random(251203)
    moduli = (2**6 * 3**4 * 5**3 * 7**2, 11**7 * 13**9 * 23**3,
              2**80 * 3**40, 2**127 - 1)

    def coefficient():
        return rng.randrange(-5000, 5001) * rng.choice((1, 0, 0, 11**3, 28, 3**4))

    def index(rows, length, d):
        solver = Kernel(length, d)
        return prod(solver.push(dict(enumerate(row))) for row in rows)

    count = 0
    for _ in range(200):
        modulus = rng.choice(moduli)
        n, scalars = rng.randrange(3, 10), rng.randrange(2, 7)
        length = n + scalars
        height = rng.randrange(1, length)
        columns = [[coefficient() for _ in range(n)] for _ in range(n)]
        rows = [[coefficient() for _ in range(length)] for _ in range(height)]
        equations = [[0] * scalars + list(r) for r in zip(*columns)] + rows
        branches = list(split_kernel(columns, scalars, lambda x, d: _apply(rows, x, d), modulus))
        _support((d for d, _ in branches), modulus)
        for d, kernel in branches:
            assert all(not any(_apply(equations, x, d)) for x in kernel)
            # Exact size of the solution set. Surjectivity of the transposed
            # basis map then certifies independence of the returned columns.
            assert index(equations, length, d) * d ** len(kernel) == d ** length
            assert index(kernel, length, d) == d ** len(kernel)
            count += 1
    return count


def tests():
    _split_tests()
    _continuation_test()
    rng = Random(261213)
    blocks = _block_tests(rng)
    cases = branches = 0
    # All two-by-two transfer matrices and all single action rows modulo 4.
    for a, b, c, e in product(range(4), repeat=4):
        columns = [[a, b], [c, e]]
        for rows in [[]] + [[row] for row in product(range(4), repeat=2)]:
            branches += len(_check(columns, 0, rows, 4))
            cases += 1
    # Signed coefficients, mixed scalar/auxiliary equations, and repeated
    # factors at odd and even primes. Enumerate every vector on every leaf.
    for modulus in (2, 3, 5, 6, 8, 9, 10, 12, 15, 18):
        for n, scalars in ((0, 3), (1, 2), (2, 1), (3, 0)):
            for height in (0, 1, 4):
                columns = [[rng.randrange(-15, 16) for _ in range(n)] for _ in range(n)]
                rows = [[rng.randrange(-15, 16) for _ in range(3)] for _ in range(height)]
                branches += len(_check(columns, scalars, rows, modulus))
                cases += 1
    return dict(exhaustive_cases=cases, branches=branches, pivot_blocks=blocks,
                large_branches=_large_tests())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(tests())
