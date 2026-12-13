"""Exact tests of the accelerated integration on faces.

For a symmetric matrix over Q[i], a linear term, and a constant, integrate
the Taylor polynomial of the exponential of the resulting quadratic on a
unit cube. Compute face transitions by integration by parts, then sum
paths through intermediate faces over a power-of-two residue ring.

This module checks the integration subroutine. The examples are deliberately
small enough to compare with a completely expanded polynomial.
"""

from itertools import combinations, product
from math import factorial, lcm, prod

import sympy as sp


def pairing(x, y):
    """Bilinear pairing without conjugation."""
    return (x.T * y)[0].expand()


def solve_consistently(matrix, rhs):
    """Choose the same solution on every visit to a face."""
    vector, free = matrix.gauss_jordan_solve(rhs)
    return vector.subs({t: 0 for t in free}).applyfunc(sp.expand)


def parts(value):
    x, y = sp.expand(value).as_real_imag()
    if not x.is_Rational or not y.is_Rational:
        raise ArithmeticError("expected real and imaginary rational parts")
    return x, y


class Cube:
    """Use -1 for a free coordinate and 0 or 1 for a fixed coordinate."""

    def __init__(self, matrix, linear, constant, degree):
        self.a = sp.Matrix(matrix)
        self.b = sp.Matrix(linear)
        self.c = sp.sympify(constant)
        self.s = self.a.rows
        self.n = degree
        if self.a != self.a.T or self.b.shape != (self.s, 1) or degree < 0:
            raise ValueError("expected a symmetric matrix and nonnegative degree")
        self.root = (-1,) * self.s

    def size(self, face):
        return self.n + self.s - face.count(-1) + 1

    def data(self, face):
        free = [i for i, side in enumerate(face) if side == -1]
        origin = sp.Matrix([max(side, 0) for side in face])
        a = self.a.extract(free, free)
        b = (2 * self.a * origin + self.b).extract(free, [0])
        c = pairing(origin, self.a * origin) + pairing(self.b, origin) + self.c
        return free, a, b, c

    def vertex(self, face):
        value = self.data(face)[3]
        return sp.Matrix([value**j / factorial(j) for j in range(self.size(face))])

    def transitions(self, face):
        """Each child has one more available degree, including the singular case."""
        free, a, b, c = self.data(face)
        dim, size = len(free), self.size(face)
        try:
            z = solve_consistently(2 * a, b)
        except ValueError:
            z = None
            v = solve_consistently(a.col_join(b.T), sp.zeros(dim, 1).col_join(sp.ones(1, 1)))
        for i, index in enumerate(free):
            for side in (0, 1):
                child = face[:index] + (side,) + face[index+1:]
                transition = sp.zeros(size, size + 1)
                sign = 2 * side - 1
                if z is None:
                    for j in range(size):
                        transition[j, j+1] = sign * v[i]
                else:
                    factor = 2*c - pairing(z, b)
                    for j in range(size):
                        if j:
                            transition[j, :] = factor * transition[j-1, :]
                        transition[j, j] += side + sign * z[i]
                        transition[j, :] /= dim + 2*j
                yield child, transition.applyfunc(sp.expand)

    def scan(self):
        """Find a single binary shift that works on every matrix entry."""
        shift = 0
        for face in product((-1, 0, 1), repeat=self.s):
            matrices = ((m for _, m in self.transitions(face))
                        if -1 in face else (self.vertex(face),))
            for matrix in matrices:
                for value in matrix:
                    for part in parts(value):
                        denominator = int(part.q)
                        shift = max(shift, (denominator & -denominator).bit_length())
        return shift

    def integrate(self):
        """Return an exact Gaussian rational, using depth-first path recomputation."""
        step = self.scan()
        integers = [r for v in (*self.a, *self.b, self.c) for r in parts(v)]
        common = lcm(*(int(x.q) for x in integers))
        denom = common**self.n * factorial(self.n) * factorial(2*self.n+1)**self.s
        shift = step * (self.s + 1)
        # Small arguments give |Taylor| < 2. For arbitrary inputs use
        # (1 + sum of coefficient moduli)^n as a safe bound.
        height = sum(abs(x) for x in integers)
        extra = 0 if height <= sp.Rational(1, 2) else self.n * int(sp.ceiling(1+height)).bit_length()
        modulus = 1 << (shift + (denom - 1).bit_length() + 4 + extra)

        def residue(value):
            real, imag = parts(value)
            if real.q != 1 or imag.q != 1:
                raise ArithmeticError("nonintegral value in the residue ring")
            return (int(real) % modulus) + sp.I * (int(imag) % modulus)

        def encode(value):
            def reduce_part(rational):
                den = int(rational.q)
                if not den % 2:
                    raise ArithmeticError("failed to clear powers of two")
                return int(rational.p) * pow(den, -1, modulus) % modulus
            real, imag = parts(value * (1 << step))
            return reduce_part(real) + sp.I * reduce_part(imag)

        def paths(face, target):
            positions = tuple(i for i in range(self.s) if face[i] != target[i])
            if not positions:
                return sp.eye(self.size(face))
            if len(positions) == 1:
                for child, matrix in self.transitions(face):
                    if child == target:
                        return matrix.applyfunc(encode)
                raise ArithmeticError("invalid target subface")
            total = sp.zeros(self.size(face), self.size(target))
            for subset in combinations(positions, len(positions) // 2):
                midway = tuple(target[i] if i in subset else face[i] for i in range(self.s))
                total = (total + paths(face, midway) * paths(midway, target)).applyfunc(residue)
            return total

        total = sp.Integer(0)
        for vertex in product((0, 1), repeat=self.s):
            values = self.vertex(vertex).applyfunc(encode)
            total = residue(total + sum(paths(self.root, vertex) * values))
        real, imag = parts(residue(total * denom))

        def center(x):
            return (int(x) + modulus // 2) % modulus - modulus // 2
        return (sp.Integer(center(real)) + sp.I * center(imag)) / (denom * (1 << shift))

    def direct(self):
        """Reference computation by enumerating monomials, only for tests."""
        x = sp.Matrix(sp.symbols(f"x0:{self.s}"))
        p = sp.Poly(pairing(x, self.a*x) + pairing(self.b, x) + self.c, *x)
        answer = sp.Integer(0)
        for j in range(self.n + 1):
            for powers, value in (p**j).terms():
                answer += value / (factorial(j) * prod(k+1 for k in powers))
        return sp.expand(answer)


def main():
    i = sp.I
    examples = [
        ([[0]], [2], 1, 7),
        ([[0]], [0], 3, 8),
        ([[-2, 1], [1, -1]], [2, -3], -1, 5),
        ([[1, 1], [1, 1]], [i, i], 0, 4),
        ([[-1, -i], [-i, 1]], [i, 1], 2, 4),
        ([[-1, -i], [-i, 1]], [i, -1], 2, 4),
        ([[1, 0, 1], [0, 0, 0], [1, 0, 1]], [1, i, -3], 2, 4),
        ([[-3, i, 0], [i, -1, 2], [0, 2, -5]], [2-i, i, 3], -2, 4),
        ([[1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1]], [1, 0, -3, 1], 2, 3),
    ]
    for index, (a, b, c, n) in enumerate(examples):
        for scale in (1, 128):
            cube = Cube(sp.Matrix(a) / scale, sp.Matrix(b) / scale, sp.Rational(c, scale), n)
            if sp.expand(cube.integrate() - cube.direct()) != 0:
                raise ArithmeticError(f"mismatch in case {index} at scale {scale}")
        print(f"case {index+1}: dimension={len(b)}, degree={n}, both scales passed", flush=True)
    print("18 exact comparisons passed")


if __name__ == "__main__":
    main()
