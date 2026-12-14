"""Certified interpolation for the 56-bit, d=7, L=15790321 example.

Run from the repository root with python3 -BS tests/decoder56.py.
The proof of the uniform bound and details of the test are in decoder56.md.
"""

from math import comb, isqrt
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.binary import Binary, Polynomials, embed_root, evaluate_binary
from reference.curves import Curve, Quotient
from reference.filtered import powers, taylor, transpose
from reference.interpolate import omega
from reference.packed import Packed


LARGE = 15790321
HORIZONTAL = (251, 237, 180, 28, 205, 91, 33, 1)
BUDGETS = (10, 27, 44)
DEGREE = BUDGETS[-1]
WINDOW = 9
BOUND = 7 * WINDOW


def _exponent(high):
    """Convert the seven high digits to an exponent using antiperiodicity."""
    return sum((16 * a + 15 - high[(i + 3) % 7]) << (8 * i)
               for i, a in enumerate(high))


class Decoder:
    """Recover from the full table, permitting an arbitrary nonzero multiplier."""

    def __init__(self, F, alpha, zs, L):
        self.F, self.alpha, self.zs, self.L = F, alpha, tuple(zs), L
        if (F.order != 2**56 or L != LARGE or not 0 < alpha < F.order
                or len(set(self.zs)) != len(self.zs) or len(self.zs) < 127
                or any(not 0 < z < F.order or F.power(z, 256) != z for z in self.zs)):
            raise ValueError("incompatible 56-bit parameters")
        self.step = (F.order - 1) // L
        self.fx = [F.power(alpha, 256**i) for i in range(7)]
        self.gx = [F.power(x, 16) for x in self.fx]
        if len(set(self.fx)) != 7:
            raise ValueError("expected relative degree seven")
        # Certify uniqueness even when the multiplier is unknown.
        if any(L % j == 0 for j in range(2, isqrt(L) + 1)):
            raise ArithmeticError("expected a prime component")
        self.projected = [F.power(alpha ^ z, self.step) for z in self.zs]
        for z, b in zip(self.zs, self.projected):
            if b != self.projected[0]:
                ratio = F.div(b, self.projected[0])
                if F.power(ratio, L) != 1:
                    raise ArithmeticError("invalid projected ratio")
                self.primitive = (self.zs[0], z, ratio)
                break
        else:
            raise ArithmeticError("all projected ratios are trivial")
        self.p = Packed(F, 2 * (DEGREE + 1))
        self.rows = []
        self.certificate = self._comparison()

    def _comparison(self):
        """Prove a one-dimensional comparison kernel, independent of R."""
        F, p = self.F, self.p
        check = Packed(F, 2 * (BOUND + 1))
        rows = []
        for z in self.zs:
            left = powers(F, F.power(z, 16), BOUND)
            right = powers(F, z, BOUND)
            norm = F.power(self.alpha ^ z, (F.order - 1) // 255)
            rows.append(check.pack(left) ^ check.scale(
                check.pack(right) << (F.bits * (BOUND + 1)), F.power(norm, 15 * WINDOW)))
            # The online equation uses norm^(-15) = norm^240 in the subfield.
            self.rows.append((p.pack(left[:DEGREE + 1]), p.scale(
                p.pack(right[:DEGREE + 1]) << (F.bits * (DEGREE + 1)), F.power(norm, 240))))
        rank = len(check.rref(rows))
        if rank != check.width - 1:
            raise ArithmeticError("comparison kernel must be a line")
        subsets = 2 * sum(comb(7, j) for m in BUDGETS for j in range(m // (WINDOW + 1) + 1))
        return dict(rows=len(rows), columns=check.width, rank=rank, dim=check.width - rank,
                    window=WINDOW, comparison_degree=BOUND, budgets=list(BUDGETS),
                    branch_bound=subsets, ratio_witness=list(self.primitive))

    def _lines(self, basis, m, stats):
        """Constrain the two matched roots of each guessed large digit."""
        if len(basis) == 1:
            stats["subsets"] += 1
            yield basis[0]
            return
        b, cols = transpose(self.p, basis)
        gates = []
        for i in range(7):
            d = taylor(b, cols[:m + 1], self.gx[i])
            a = taylor(b, cols[DEGREE + 1:DEGREE + 2 + m], self.fx[(i - 3) % 7])
            gates.append(d[:WINDOW + 1] + a[:WINDOW + 1])

        def visit(start, left, rows):
            stats["subsets"] += 1
            sub = b.kernel(rows)
            if len(sub) == 1:
                line = 0
                for coeff, pair in zip(b.unpack(sub[0]), basis):
                    line ^= self.p.scale(pair, coeff)
                yield line
            elif sub and left:
                for j in range(start, 7):
                    yield from visit(j + 1, left - 1, rows + gates[j])

        yield from visit(0, m // (WINDOW + 1), [])

    def _candidate(self, pair, m):
        """Read the exponent from the factors of the first component."""
        d = self.p.unpack(pair)[:m + 1]
        if not d[-1]:
            return None
        poly = Polynomials(self.F)
        high = [poly.multiplicity(d, [x, 1]) for x in self.gx]
        if max(high) > 15 or sum(high) != m:
            return None
        coordinate, rem = divmod(_exponent(high), self.step)
        if rem or not 0 < coordinate < self.L:
            return None
        return coordinate

    def recover(self, R):
        """Return t and lambda for R[z] = lambda * (alpha+z)^(t*step)."""
        F, p = self.F, self.p
        values = [R.get(z) for z in self.zs]
        if any(not isinstance(y, int) or not 0 < y < F.order for y in values):
            raise ArithmeticError("missing or invalid sample")
        stats = dict(kernel_dim=0, filtered_dim=0, degree=0, sign=0, subsets=0, lines=0)
        if all(y == values[0] for y in values):
            return dict(coordinate=0, scalar=values[0], **stats)

        z0, z1, ratio = self.primitive
        target = F.div(R[z1], R[z0])
        for sign in (1, -1):
            # For the reciprocal table multiply the equation through by R.
            rows = [(d ^ p.scale(a, y)) if sign == 1 else (p.scale(d, y) ^ a)
                    for (d, a), y in zip(self.rows, values)]
            kernel = p.kernel(rows)
            basis = list(p.degree_basis(kernel, DEGREE + 1))
            for m in BUDGETS:
                sub = [(u, v, pair) for u, v, pair in basis if u <= m and v <= m]
                if not any(u == m for u, _, _ in sub) or not any(v == m for _, v, _ in sub):
                    continue
                for line in self._lines([pair for _, _, pair in sub], m, stats):
                    stats["lines"] += 1
                    t = self._candidate(line, m)
                    if t is None:
                        continue
                    t = sign * t % self.L
                    if F.power(ratio, t) != target:
                        continue
                    scalar = F.div(R[z0], F.power(self.projected[0], t))
                    if any(F.mul(scalar, F.power(base, t)) != y
                           for base, y in zip(self.projected, values)):
                        raise ArithmeticError("inconsistent samples")
                    stats.update(kernel_dim=len(kernel), filtered_dim=len(sub), sign=sign, degree=m)
                    return dict(coordinate=t, scalar=scalar, **stats)
        raise ArithmeticError("no valid projected coordinate")


def _minor(k, modulus, zs, width):
    """Independent scalar check of a square minor over the small field."""
    poly = Polynomials(k)
    degree = 7 * width
    size = 2 * degree + 1
    matrix = []
    for z in zs[:size]:
        twist = k.power(poly.evaluate(modulus, z), 15 * width)
        matrix.append([k.power(z, 16 * j) for j in range(degree + 1)]
                      + [k.mul(twist, k.power(z, j)) for j in range(degree)])
    det = 1
    for i in range(size):
        j = next((j for j in range(i, size) if matrix[j][i]), None)
        if j is None:
            return 0
        matrix[i], matrix[j] = matrix[j], matrix[i]
        pivot = matrix[i]
        det = k.mul(det, pivot[i])
        inverse = k.inv(pivot[i])
        for row in matrix[i + 1:]:
            factor = k.mul(row[i], inverse)
            if factor:
                for col in range(i, size):
                    row[col] ^= k.mul(factor, pivot[col])
    return det


def example():
    """Use the same two embeddings and marked quotient as the 56-bit test."""
    k, F = Binary(0x11b), Binary(0x100000000000095)
    qu = Quotient(Curve(k, 0, 34), (20, 234), 7, (33, 123))
    assert tuple(qu.J.f) == HORIZONTAL
    root = embed_root(k.modulus, F)
    emb = [evaluate_binary(x, root, F) for x in range(256)]
    alpha = Polynomials(F).root_of_split([emb[x] for x in qu.J.f])
    zs = [emb[z] for z in omega(k, k.sqrt(34), 0)]
    return Decoder(F, alpha, zs, LARGE)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    dec = example()
    F = dec.F
    assert dec.step == 17 * (16**7 - 1)
    assert len(dec.zs) == 130 and dec.certificate["rank"] == 127
    assert dec.certificate["branch_bound"] == 272
    assert dec.primitive == (1, 21645936426150417, 2857184018863509)
    print("comparison", dec.certificate, flush=True)
    k = Binary(0x11b)
    zs = omega(k, k.sqrt(34), 0)
    minors = [_minor(k, HORIZONTAL, zs, width) for width in (9, 7)]
    assert minors == [197, 167]
    print("small-field determinants", minors, flush=True)
    # Include all three exact budgets, their reciprocals and four large digits.
    cases = [0, 1, LARGE - 1, 10004401, 7898306]
    for high in ([10, 0, 0, 0, 0, 0, 0], [14, 13, 0, 0, 0, 0, 0],
                 [10, 10, 10, 10, 4, 0, 0]):
        t, rem = divmod(_exponent(high), dec.step)
        assert not rem
        cases.extend((t, LARGE - t))
    observed = set()
    for i, t in enumerate(cases):
        scalar = F.power(3, 123 * i + 1)
        R = {z: F.mul(scalar, F.power(dec.alpha ^ z, dec.step * t)) for z in dec.zs}
        ans = dec.recover(R)
        assert ans["coordinate"] == t and ans["scalar"] == scalar
        assert ans["subsets"] <= dec.certificate["branch_bound"]
        if t == 1:
            assert ans["filtered_dim"] == 6
        if t == 7898306:
            assert ans["kernel_dim"] == 8 and ans["filtered_dim"] == 2
        observed.add((ans["degree"], ans["sign"]))
        print("coordinate", t, "degree", ans["degree"], "sign", ans["sign"],
              "filtered dimension", ans["filtered_dim"], "subsets", ans["subsets"], flush=True)
    assert observed == {(0, 0)} | {(m, sign) for m in BUDGETS for sign in (1, -1)}
    for revised in (0, F.mul(R[dec.zs[-1]], dec.primitive[2])):
        bad = R.copy()
        bad[dec.zs[-1]] = revised
        try:
            dec.recover(bad)
        except ArithmeticError:
            pass
        else:
            raise AssertionError("corrupted sample accepted")
    print("synthetic checks passed, including corruptions")


if __name__ == "__main__":
    main()
