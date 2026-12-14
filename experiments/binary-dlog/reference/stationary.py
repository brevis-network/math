"""Scalar readout by linear constraints from one grid at a time.

The input is a family of sparse integer matrices reduced modulo L^2, diagonal
weights, and the common vector modulo L. The hypotheses are the orthogonality,
norm, cross-Gram and primitive true-vector identities in paper/stationary.tex.
The implementation never receives that true vector or a factorization.
Intended for exact small instances, with Python's integer arithmetic.
"""

from dataclasses import dataclass
from math import gcd

from .kernel import Kernel


def dot(row, vector):
    return sum(a * vector.get(j, 0) for j, a in row.items())


def apply(rows, vector, modulus):
    return [dot(row, vector) % modulus for row in rows]


def adjoint(rows, coefficients, modulus):
    result = {}
    for row, b in zip(rows, coefficients, strict=True):
        if b:
            for j, a in row.items():
                result[j] = (result.get(j, 0) + a*b) % modulus
    return {j: a for j, a in result.items() if a}


def support(modulus, value):
    """Full prime powers of modulus whose primes divide value."""
    return gcd(modulus, pow(value, modulus.bit_length(), modulus))


@dataclass(frozen=True)
class Piece:
    anchor: int
    modulus: int
    labels: tuple[int, ...]
    directions: int
    restrictions: int


def readout(matrices, weights, anchor, x, modulus):
    """Return divided pairings, valid for any preimage of a multiple of Psi."""
    square = modulus**2
    cx = apply(matrices[anchor], x, square)
    wc = [a*b % square for a, b in zip(weights, cx, strict=True)]
    ans = []
    for grid in matrices:
        y = apply(grid, x, square)
        div, rem = divmod(sum(a*b for a, b in zip(wc, y, strict=True)), modulus)
        if rem:
            raise ArithmeticError("a pairing is not divisible by the modulus")
        ans.append(div % modulus)
    return tuple(ans)


def stationary_space(matrices, weights, psi, width, modulus, anchor):
    """Solve Cx=a Psi and the linear conditions indexed by generators of ker C."""
    c = matrices[anchor]
    null = Kernel(width, modulus)
    solution = Kernel(width + 1, modulus)
    for row, target in zip(c, psi, strict=True):
        rem = {j: a % modulus for j, a in row.items() if a % modulus}
        null.push(rem)
        if target % modulus:
            rem[width] = (-target) % modulus
        solution.push(rem)
    before = solution.changed
    for v in null.columns.values():
        cv = apply(c, v, modulus**2)
        assert all(a % modulus == 0 for a in cv)
        wc = [w*(a//modulus) % modulus for w, a in zip(weights, cv, strict=True)]
        for grid in matrices:
            solution.push(adjoint(grid, wc, modulus))
    return solution, len(null.columns), solution.changed - before


def pieces(matrices, weights, psi, width, modulus):
    """Generate disjoint components on which a normalized readout is available."""
    if modulus < 2 or width < 1 or not matrices or not psi or len(psi) != len(weights):
        raise ValueError("invalid dimensions or modulus")
    for grid in matrices:
        if len(grid) != len(psi) or any(not 0 <= j < width for row in grid for j in row):
            raise ValueError("incompatible grid")
    remaining = modulus
    for i in range(len(matrices)):
        solution, h, changed = stationary_space(matrices, weights, psi, width, modulus, i)
        for x in solution.columns.values():
            missing = support(remaining, x.get(width, 0))
            m = remaining // missing
            if m == 1:
                continue
            raw = readout(matrices, weights, i, x, modulus)
            if gcd(raw[i], m) != 1:
                raise ArithmeticError("anchor does not give a primitive readout")
            inv = pow(raw[i], -1, m)
            yield Piece(i, m, tuple(r*inv % m for r in raw), h, changed)
            remaining = missing
            if remaining == 1:
                return
    raise ArithmeticError("anchors do not cover all prime factors")


def table(matrices, weights, psi, width, modulus):
    """Combine the stationary pieces by CRT, preserving one common unit scale."""
    answer = [0]*len(matrices)
    for piece in pieces(matrices, weights, psi, width, modulus):
        cofactor = modulus // piece.modulus
        scale = cofactor * pow(cofactor, -1, piece.modulus)
        answer = [(a + scale*b) % modulus for a, b in zip(answer, piece.labels, strict=True)]
    if gcd(modulus, *answer) != 1:
        raise ArithmeticError("nonprimitive combined projection")
    return answer


def dual_anchor(matrices, psi, width, modulus, anchor):
    """Solve for just the common row at one anchor, using only residues.

    The ideal of its values on Psi is exactly the ideal of the unknown
    anchor scalar. Its generators are the values on the returned columns.
    """
    null = Kernel(width, modulus)
    for row in matrices[anchor]:
        null.push(row)
    dual = Kernel(len(psi), modulus)
    for t in null.columns.values():
        for grid in matrices:
            dual.push({j: x for j, x in enumerate(apply(grid, t, modulus)) if x})
    return dual


def normalized_preimage(c, psi, width, m):
    """Solve Cx=Psi after the dual pass has selected a suitable divisor."""
    sol = Kernel(width+1, m)
    for row, b in zip(c, psi, strict=True):
        sol.push({**row, width: -b % m})
    col = sol.primitive([width])
    inv = pow(col.pop(width), -1, m)
    return {j: x*inv % m for j, x in col.items()}


def dual_table(matrices, psi, width, modulus):
    """Recover the whole table by residue-level linear solves and CRT.

    No weights, divided pairings or lifted matrices enter this algorithm.
    Existence uses the lifted pairing identities proved in the paper.
    """
    if modulus < 2 or width < 1 or not matrices or not psi:
        raise ValueError("invalid dimensions or modulus")
    for grid in matrices:
        if len(grid) != len(psi) or any(not 0 <= j < width for row in grid for j in row):
            raise ValueError("incompatible grid")
    answer = [0]*len(matrices)
    remaining = modulus
    for j, c in enumerate(matrices):
        # Recompute null directions at the actual remaining precision.
        dual = dual_anchor(matrices, psi, width, remaining, j)
        for row in dual.columns.values():
            a = sum(psi[i]*v for i, v in row.items())
            missing = support(remaining, a)
            m = remaining // missing
            if m == 1:
                continue
            x = normalized_preimage(c, psi, width, m)
            cofactor = modulus // m
            multiplier = cofactor * pow(cofactor*a, -1, m)
            for i, grid in enumerate(matrices):
                b = sum(v*dot(grid[k], x) for k, v in row.items())
                answer[i] = (answer[i]+multiplier*b) % modulus
            assert answer[j] % m == 1
            remaining = missing
            if remaining == 1:
                return answer
    raise ArithmeticError("the dual rows do not cover every component")


def simultaneous_rows(matrices, psi, width, modulus, anchor=None):
    """Solve the row identities directly for small examples.

    A fixed anchor retains only its incident pairs. With no anchor,
    all pairs are imposed. This uses one row of unknowns per grid.
    """
    height = len(psi)
    count = len(matrices)
    result = Kernel(count*height, modulus)
    for j in range(count):
        if anchor is not None and anchor != j:
            continue
        for i in range(count if anchor is not None else j):
            if i == j:
                continue
            equations = [{} for _ in range(width)]
            for src, dst, sign in ((i, j, 1), (j, i, -1)):
                for a, row in enumerate(matrices[src]):
                    for b, x in row.items():
                        equations[b][dst*height+a] = sign*x % modulus
            for equation in equations:
                result.push(equation)
    for col in result.columns.values():
        y = [0]*count
        for index, a in col.items():
            j, t = divmod(index, height)
            y[j] = (y[j]+a*psi[t]) % modulus
        yield y
