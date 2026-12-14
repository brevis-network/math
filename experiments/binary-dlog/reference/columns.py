"""Two-stage column elimination with unit pivots over unfactored moduli.

The first stage carries the columns of C X alongside X. The second uses a
linear action on full columns and keeps only one vector of observations at a
time. This small-scale implementation uses ordinary dense column operations.
"""

from math import gcd


def _unit(length, i):
    column = [0] * length
    column[i] = 1
    return column


def _leaf(values, modulus):
    """Return (modulus, pivot row or None, scale) for this one column.

    Compute just the split decisions before yielding any basis. A suspended
    generator at every leaf would otherwise keep all observation vectors.
    """
    branches = []
    for row, value in enumerate(values):
        z = value % modulus
        if not z:
            continue
        g = gcd(z, modulus)
        # Keep full prime powers away from g. On that branch z is a unit.
        unit_part = modulus
        if g > 1:
            unit_part //= gcd(modulus, pow(g, modulus.bit_length(), modulus))
        if unit_part > 1:
            branches.append((unit_part, row, pow(z, -1, unit_part)))
        if g == 1:
            return branches
        # On the remaining branch this coordinate and all earlier ones
        # vanish modulo g. Higher powers above g are intentionally dropped.
        modulus = g
    branches.append((modulus, None, 1))
    return branches


def _clear(columns, pivots, rows, image, modulus):
    """Subtract P (A_J X) using the normalization A_J P = I."""
    if not rows:
        return columns
    result = []
    for column in columns:
        values = image(column, modulus)
        for pivot, row in zip(pivots, rows):
            factor = values[row] % modulus
            if factor:
                column = [a - factor * b for a, b in zip(column, pivot)]
        del values
        result.append([a % modulus for a in column])
    return result


def _basis(columns, image, modulus):
    """Yield (D, P, J, Z) with A_J P = I and A Z = 0 modulo D.

    The concatenation [P Z] is an invertible change of the input columns.
    Completed subproblems survive every further reduction of the modulus.
    Columns are never mutated, so sibling branches can share their prefix.
    """
    if not columns:
        yield modulus, [], [], []
        return
    if len(columns) == 1:
        column = columns[0]
        for d, row, scale in _leaf(image(column, modulus), modulus):
            normalized = [a * scale % d for a in column]
            if row is None:
                yield d, [], [], [normalized]
            else:
                yield d, [normalized], [row], []
        return
    mid = len(columns) // 2
    for m, p1, j1, z1 in _basis(columns[:mid], image, modulus):
        right = _clear(columns[mid:], p1, j1, image, m)
        for d, p2, j2, z2 in _basis(right, image, m):
            left = _clear(p1, p2, j2, image, d)
            yield d, left + p2, j1 + j2, z1 + z2


def split_kernel(columns, scalar_count, action, modulus):
    """Yield (D, kernel) for pairwise coprime divisors D > 1 of modulus.

    The D cover every input prime, possibly at reduced exponents. For each
    D, kernel is a list of basis columns for all (s, p) modulo D satisfying
    C p = 0 and action(s || p, D) = 0. The square integer matrix C is given
    by columns. The first scalar_count entries of each result are s.

    The callback must evaluate the same linear map modulo every divisor D.
    All callback inputs and returned kernel entries lie in range(D).
    """
    n = len(columns)
    if modulus < 1 or scalar_count < 0:
        raise ValueError("expected a positive modulus and a nonnegative scalar count")
    if any(len(column) != n for column in columns):
        raise ValueError("expected a square transfer matrix in column order")
    if modulus == 1:
        return

    # Stacking [X; C X] means every change of basis updates the cache too.
    stacked = [_unit(n, i) + [a % modulus for a in column]
               for i, column in enumerate(columns)]

    def cached(column, d):
        return column[n:]

    def observe(column, d):
        # A completed block may still use representatives from a parent.
        return action([a % d for a in column], d)

    for m, _, _, null in _basis(stacked, cached, modulus):
        family = [_unit(scalar_count + n, i) for i in range(scalar_count)]
        family.extend([0] * scalar_count + [a % m for a in column[:n]]
                      for column in null)
        for d, _, _, kernel in _basis(family, observe, m):
            yield d, [[a % d for a in column] for column in kernel]
