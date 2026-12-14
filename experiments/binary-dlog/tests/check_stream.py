"""Integer arithmetic checks for the two-pass rational solve in paper/folding.tex.

Small synthetic matrices let us compare every bit and every reported
integer with rational Gaussian elimination. No field logarithms are used.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import gcd, lcm
from random import Random

if not __debug__:
    raise RuntimeError("run with assertions enabled")

rng = Random(620817)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def product(matrix, column):
    return [dot(row, column) for row in matrix]


def solve(matrix, rhs):
    """Rational reference, using all coordinates."""
    n = len(matrix)
    work = [list(map(Fraction, row + [b])) for row, b in zip(matrix, rhs, strict=True)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if work[i][j])
        work[j], work[pivot] = work[pivot], work[j]
        value = work[j][j]
        work[j] = [a / value for a in work[j]]
        for i in range(n):
            if i != j:
                work[i] = [
                    a - work[i][j] * b for a, b in zip(work[i], work[j], strict=True)
                ]
    return [row[-1] for row in work]


def digits(matrix, rhs, t, width):
    """Little-endian bit vectors for the solution with right hand side t*rhs."""
    n = len(matrix)
    residual = [0] * n
    bound = max(map(abs, rhs)) + max(sum(map(abs, row)) for row in matrix)
    for j in range(width):
        bit = (t >> j) & 1
        y = [residual[i] + bit * rhs[i] for i in range(n)]
        v = [e % 2 for e in y]
        diff = [a - b for a, b in zip(y, product(matrix, v), strict=True)]
        assert all(r % 2 == 0 for r in diff)
        residual = [r // 2 for r in diff]
        assert max(map(abs, residual)) <= bound
        yield v


def reconstruct(x, modulus, bound):
    old, cur = modulus, x
    a, b = 0, 1
    while cur > 2 * bound:
        q, r = divmod(old, cur)
        old, cur = cur, r
        a, b = b, a - q * b
    assert b != 0 and (cur - x * b) % modulus == 0
    return Fraction(cur, b)


def candidate(matrix, rhs, L, indices, subsets):
    n = len(matrix)
    U = max(2, max(map(abs, rhs)), max(max(map(abs, row)) for row in matrix))
    B = n * L * (n * U) ** n
    width = (16 * B * B - 1).bit_length()
    modulus = 1 << width
    # The test retains the selected sums as ordinary integers for ease of comparison.
    narrow = [0] * len(subsets)
    carries = [0] * len(subsets)
    for j, v in enumerate(digits(matrix, rhs, L, width)):
        for i, subset in enumerate(subsets):
            carries[i], bit = divmod(carries[i] + sum(v[k] for k in subset), 2)
            narrow[i] |= bit << j
    sums = [reconstruct(total, modulus, B) for total in narrow]
    delta = lcm(*(f.denominator for f in sums))
    residues = [0] * len(indices)
    two = 1 % L
    for j, v in enumerate(digits(matrix, rhs, L * delta, width)):
        for i, k in enumerate(indices):
            residues[i] = (residues[i] + v[k] * two) % L
        two = (2 * two) % L
        if j == width - 1:
            for i, k in enumerate(indices):
                residues[i] = (residues[i] - v[k] * two) % L
    return sums, delta, residues


def rank_mod(matrix, p):
    basis = {}
    for data in matrix:
        row = [v % p for v in data]
        for j, x in enumerate(row):
            if x:
                if j in basis:
                    row = [(a - x * b) % p for a, b in zip(row, basis[j], strict=True)]
                else:
                    basis[j] = [a * pow(x, -1, p) % p for a in row]
                    break
    return len(basis)


def test_toeplitz():
    # Verify the unique minimum across *all* nonzero row minors and
    # all permutations, including deliberately repeated and zero rows.
    checked = 0
    for p in (3, 5, 7, 101):
        for n in range(1, 6):
            identity = [[int(i == j) for i in range(n)] for j in range(n)]
            for _ in range(12):
                extra = [rng.choices(range(p), k=n), [0] * n]
                extra.append(extra[0][:])
                rows = identity + extra
                rng.shuffle(rows)
                greedy = []
                for i in range(len(rows)):
                    if rank_mod([rows[r] for r in greedy + [i]], p) > len(greedy):
                        greedy.append(i)
                costs = []
                for sub in combinations(range(len(rows)), n):
                    if rank_mod([rows[j] for j in sub], p) == n:
                        for order in permutations(sub):
                            costs.append(
                                (
                                    sum((n + j - i) ** 2 for i, j in enumerate(order)),
                                    order,
                                )
                            )
                costs.sort()
                assert costs[0][1] == tuple(greedy)
                assert len(costs) == 1 or costs[0][0] < costs[1][0]
                checked += 1
    return checked


def test_stream():
    count = recovered = local = missed = 0
    for n in range(1, 9):
        for _ in range(40):
            matrix = [
                [int(i == j) + 2 * rng.randrange(-10, 11) for j in range(n)]
                for i in range(n)
            ]
            rhs = [rng.randrange(-13, 14) for _ in range(n)]
            L = rng.choice((3, 9, 15, 25, 45, 77, 105, 343))
            indices = sorted(rng.sample(range(n), rng.randrange(1, n + 1)))
            expected = [L * val for val in solve(matrix, rhs)]
            truth = lcm(*(expected[i].denominator for i in indices))
            for repetitions in (1, 16):
                subsets = [
                    [i for i in indices if rng.getrandbits(1)]
                    for _ in range(repetitions)
                ]
                sums, delta, residues = candidate(matrix, rhs, L, indices, subsets)
                assert sums == [sum(expected[i] for i in s) for s in subsets]
                assert truth % delta == 0 and truth % 2 == 1
                count += 1
                if delta != truth:
                    missed += 1
                    continue
                assert residues == [int(truth * expected[i]) % L for i in indices]
                recovered += 1
                if gcd(delta, L) == 1:
                    mod_values = [
                        expected[i].numerator * pow(expected[i].denominator, -1, L) % L
                        for i in indices
                    ]
                    assert residues == [(delta * a) % L for a in mod_values]
                    local += 1
    assert 0 < missed < count and 0 < local <= recovered
    return count, recovered, local, missed


if __name__ == "__main__":
    print("Toeplitz minimal weights verified", test_toeplitz())
    total, full, units, misses = test_stream()
    print("Subset reconstructions", total)
    print("Common denominator recovered", full)
    print("Common unit scale verified", units)
    print("Undersampled and missed, requiring a separate final test", misses)
