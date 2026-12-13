"""Deterministic exact closest vectors by Voronoi cells.

The basis is given as a tuple of integer vectors. Lower-rank preprocessing
uses the already constructed prefix lists. Every list stores both signs
implicitly. The exact walk works for arbitrary targets and also lists ties.

See the discussion of Micciancio and Voulgaris in the manuscript. This
implementation uses the maximizing inequality for the walk and includes
redundant representatives in the cell description.
"""

from functools import lru_cache
from math import isqrt

from flint import fmpq as Q, fmpz_mat

from theta_lattice import _lll


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def add_scaled(x, a, v):
    return tuple(b+a*c for b, c in zip(x, v, strict=True))


def inequality(vectors, x):
    """Find the signed vector maximizing 2*<x,v>/||v||^2 exactly."""
    num, den, move = 0, 1, None
    for v, norm in vectors:
        a = 2*dot(x, v)
        if abs(a)*den > num*norm:
            num, den = abs(a), norm
            move = v if a > 0 else tuple(-z for z in v)
    return num, den, move


def descend(vectors, x, step=1):
    """Find one minimum of x + step*L by successive halvings of the cell."""
    if step < 1:
        raise ValueError("positive lattice scale required")
    a, b, v = inequality(vectors, x)
    scale = step
    while a > scale*b:
        scale *= 2
    visits = 1
    while scale > step:
        scale //= 2
        while a > scale*b:
            # The largest violation never exceeds two at this scale.
            if a > 2*scale*b:
                raise ArithmeticError("invalid initial cell")
            y = add_scaled(x, -scale, v)
            n, d, w = inequality(vectors, y)
            if n*b > a*d or dot(y, y) >= dot(x, x):
                raise ArithmeticError("Voronoi descent invariant failed")
            x, a, b, v = y, n, d, w
            visits += 1
    return x, visits


def parity_sum(rows, mask, size):
    value = (0,)*size
    for i, row in enumerate(rows):
        if (mask >> i) & 1:
            value = add_scaled(value, 1, row)
    return value


def prefix_list(rows, earlier):
    """One shortest representative for each nonzero coefficient parity."""
    d = len(rows)
    # Nearest-plane rounding in 2*L and the LLL property bound the
    # absolute final coefficient by sqrt(2**d - 1).
    width = isqrt((1 << d)-1)
    last = rows[-1]
    reps = []
    for mask in range(1, 1 << d):
        offset = parity_sum(rows[:-1], mask, len(last))
        odd = mask >> (d-1)
        best = candidate = None
        for k in range(-width + ((width+odd) & 1), width+1, 2):
            shifted = add_scaled(offset, k, last)
            y, _ = descend(earlier, shifted, 2)
            score = dot(y, y)
            if best is None or (score, y) < (best, candidate):
                best, candidate = score, y
        if not best:
            raise ArithmeticError("empty or singular parity class")
        reps.append((candidate, best))
    return tuple(reps)


@lru_cache(maxsize=128)
def preprocess(rows):
    """Clear input denominators before calling this routine."""
    d = len(rows)
    if not d or len(rows[0]) < d or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("expected full row rank in a common ambient space")
    matrix = fmpz_mat(rows)
    if not (matrix * matrix.transpose()).det():
        raise ValueError("singular basis")
    reduced = _lll(tuple(tuple(map(Q, row)) for row in rows))
    if any(x.q != 1 for row in reduced for x in row):
        raise ValueError("expected integer basis vectors")
    small = tuple(tuple(int(x.p) for x in row) for row in reduced)
    vectors = ()
    for k in range(1, d+1):
        vectors = prefix_list(small[:k], vectors)
    return vectors


def all_nearest(rows, shift):
    """Minimize ||shift + sum_i z_i rows_i|| and list every tied point."""
    cells = preprocess(rows)
    if len(shift) != len(rows[0]):
        raise ValueError("inconsistent ambient dimension")
    p, visits = descend(cells, shift)
    best = dot(p, p)
    tied, todo = {p}, [p]
    while todo:
        x = todo.pop()
        for v, norm in cells:
            a = 2*dot(x, v)
            if abs(a) > norm:
                raise ArithmeticError("point outside the final cell")
            if abs(a) == norm:
                y = add_scaled(x, -1 if a > 0 else 1, v)
                if y not in tied:
                    tied.add(y)
                    todo.append(y)
                    visits += 1
    if len(tied) > 1 << len(rows):
        raise ArithmeticError("too many tied nearest points")
    return best, tuple(sorted(tied)), visits
