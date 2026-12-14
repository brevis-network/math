"""Certified degree-8 interpolation for the three large factors of 2**64-1.

Run with python3 -BS tests/decoder64.py. Add --minors for a separate
determinant check of the rank certificates. See decoder64.md for the proof.
The decoder only receives the field, the sample points and the scaled table.
"""

import argparse
from functools import lru_cache
from itertools import product
import json
from math import isqrt
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.binary import Binary, Polynomials, embed_root, evaluate_binary
from reference.curves import Curve, Quotient
from reference.filtered import powers, taylor, transpose
from reference.interpolate import omega
from reference.packed import Packed

FACTORS = (641, 65537, 6700417)
Q = 256
D = 8
HALF = 16
DEGREE = 60
WIDTH = DEGREE + 1


def _product(field, values):
    result = 1
    for x in values:
        result = field.mul(result, x)
    return result


def _boxes(pairs):
    """Lower bounds for all eight low digits, modulo cyclic rotation."""
    boxes = set()
    for bounds in product(((0, 11), (5, 5), (11, 0)), repeat=pairs):
        # The middle interval alone on every pair would give only 40
        # constraints. Bisect its first interval in that case.
        choices = ((5, 8), (8, 5)) if all(x == (5, 5) for x in bounds) else bounds[:1]
        for first in choices:
            left, right = zip(first, *bounds[1:])
            orders = (left + right) * (4 // pairs)
            boxes.add(min(orders[i:] + orders[:i] for i in range(D)))
    return sorted(boxes)


@lru_cache(maxsize=3)
def _geometry(field, alpha, zs):
    """Prepare interpolation rows and verify a rank bound independent of R and L."""
    if (not isinstance(field, Binary) or field.bits != 64 or not 0 < alpha < field.order
            or len(set(zs)) != len(zs) or len(zs) <= 120
            or any(not 0 < z < field.order or field.power(z, Q) != z for z in zs)):
        raise ValueError("expected 64-bit field and distinct nonzero samples in GF(256)")
    fx = tuple(field.power(alpha, Q**i) for i in range(D))
    gx = tuple(field.power(x, HALF) for x in fx)
    if len(set(fx)) != D:
        raise ValueError("alpha must have relative degree eight")

    # The degree-60 pair has 122 columns. At most four binary choices
    # reduce its true branch to a line, as certified below.
    packed = Packed(field, 2 * WIDTH)
    left, right = [], []
    check = Packed(field, 57 + 121)
    rows = []
    for z in zs:
        y = field.power(z, HALF)
        norm = _product(field, (z ^ x for x in fx))
        py, pz = powers(field, y, DEGREE), powers(field, z, 120)
        left.append(packed.pack(py))
        right.append(packed.scale(packed.pack([0] * WIDTH + pz[:WIDTH]),
                                  field.power(norm, -15)))

        # G_cap(y)/F_cap(z) = norm**(16*7-15).
        weight = field.power(norm, 97)
        rows.append(check.pack(py[:57]) ^
                    check.scale(check.pack([0] * 57 + pz), weight))

    kernel = check.kernel(rows)
    if not kernel:
        raise ArithmeticError("the canonical comparison pair is missing")
    b, columns = transpose(check, kernel)
    jets = [taylor(b, columns[57:], x)[:11] for x in fx]
    certificates = {}
    for pairs in (4, 2):
        local = []
        for lower in _boxes(pairs):
            constraints = [row for jet, n in zip(jets, lower) for row in jet[:n]]
            rank = len(b.rref(constraints))
            if rank != len(kernel) - 1:
                raise ArithmeticError("a local comparison space is not a line")
            local.append(dict(orders=lower, rows=len(constraints), rank=rank))
        certificates[pairs] = dict(rows=len(zs), columns=check.width,
                                   rank=check.width - len(kernel), dim=len(kernel),
                                   left_degree=56, right_degree=120, local_checks=local)
    return packed, tuple(left), tuple(right), gx + fx, certificates


def _groups(L):
    """Choices of the higher-multiplicity roots among g_0,...,g_7."""
    if L == 65537:
        # Repeated blocks and complement at offset two.
        return [((i, i + 4), (i + 2, i + 6)) for i in (0, 1)]
    return [((i,), (i + 4,)) for i in range(4)]


def _restrict(packed, pivots, rows):
    """Add vanishing constraints to an echelon basis over the kernel coordinates."""
    out = dict(pivots)
    for row in rows:
        while row:
            i = ((row & -row).bit_length() - 1) // packed.bits
            a = packed.at(row, i)
            if i not in out:
                if len(out) + 1 == packed.width:
                    return None
                out[i] = packed.scale(row, packed.field.inv(a))
                break
            row ^= packed.scale(out[i], a)
    return out


def _line(packed, pivots):
    """Unique normalized vector of a one-dimensional nullspace."""
    field = packed.field
    v = [0] * packed.width
    for i in range(packed.width - 1, -1, -1):
        if i not in pivots:
            v[i] = 1
        else:
            for j in range(i + 1, packed.width):
                if v[j]:
                    v[i] ^= field.mul(packed.at(pivots[i], j), v[j])
    return tuple(v)


def _orders(packed, jets, v):
    """Return all exact multiplicities, or None if some exceed fifteen."""
    field = packed.field
    support = [(i, x) for i, x in enumerate(v) if x]
    result = []
    for jet in jets:
        for t, row in enumerate(jet):
            c = 0
            for i, x in support:
                c ^= field.mul(packed.at(row, i), x)
            if c:
                result.append(t)
                break
        else:
            return None
    return result


class Decoder:
    """Recover the scaled coordinate table with a finite all-exponent certificate."""

    def __init__(self, F, alpha, zs, L):
        if L not in FACTORS or any(L % d == 0 for d in range(2, isqrt(L) + 1)):
            raise ValueError("expected a supported prime factor of 2**64-1")
        self.F, self.alpha, self.zs, self.L = F, alpha, tuple(zs), L
        self.packed, self.left, self.right, self.roots, proof = _geometry(F, alpha, self.zs)
        self.step, rem = divmod(F.order - 1, L)
        self.groups = _groups(L)
        if rem or (16**(4 if L == 65537 else 8) + 1) % L:
            raise ArithmeticError("incompatible exponent period")
        self.bases = tuple(F.power(alpha ^ z, self.step) for z in self.zs)
        for i, base in enumerate(self.bases):
            if base != self.bases[0]:
                ratio = F.div(base, self.bases[0])
                if F.power(ratio, L) != 1:
                    raise ArithmeticError("projected ratio has incorrect order")
                self.witness = i, ratio
                break
        else:
            raise ArithmeticError("no nonconstant projected ratio")
        self.certificate = dict(proof[len(self.groups)], branch_bound=2**len(self.groups),
                                ratio_witness=[self.zs[0], self.zs[i], ratio])

    def recover(self, R):
        """Recover c and lambda in R[z] = lambda * (alpha+z)**(step*c)."""
        field = self.F
        values = [R.get(z) for z in self.zs]
        if any(not isinstance(v, int) or not 0 < v < field.order for v in values):
            raise ArithmeticError("missing or invalid sample")
        stats = dict(kernel_dim=0, nodes=0, lines=0, exact_division_matches=0)
        if all(v == values[0] for v in values):
            return dict(coordinate=0, scalar=values[0], constant=True, **stats)

        p = self.packed
        rows = [left ^ p.scale(right, r)
                for left, right, r in zip(self.left, self.right, values)]
        kernel = p.kernel(rows)
        if not kernel:
            raise ArithmeticError("empty interpolation space")
        stats["kernel_dim"] = len(kernel)
        b, columns = transpose(p, kernel)
        jets = []
        for i, root in enumerate(self.roots):
            start = 0 if i < D else WIDTH
            jets.append(taylor(b, columns[start:start + WIDTH], root)[:16])

        seen = set()

        def candidates(depth, pivots):
            stats["nodes"] += 1
            if len(pivots) == b.width - 1:
                v = _line(b, pivots)
                if v in seen:
                    return
                seen.add(v)
                stats["lines"] += 1
                orders = _orders(b, jets, v)
                if orders is None or sum(orders[:D]) != DEGREE or sum(orders[D:]) != DEGREE:
                    return
                x = sum((16 * orders[i] + 15 - orders[D + i]) << (8 * i)
                        for i in range(D))
                coordinate, rem = divmod(x, self.step)
                if not rem and 0 < coordinate < self.L:
                    stats["exact_division_matches"] += 1
                    yield coordinate
                return
            if depth == len(self.groups):
                # The proof excludes this case on the true branch.
                return
            for indices in self.groups[depth]:
                extra = (row for i in indices for row in jets[i][:8])
                child = _restrict(b, pivots, extra)
                if child is not None:
                    yield from candidates(depth + 1, child)

        i, ratio = self.witness
        target = field.div(values[i], values[0])
        for coordinate in candidates(0, {}):
            if field.power(ratio, coordinate) != target:
                continue
            scalar = field.div(values[0], field.power(self.bases[0], coordinate))
            for base, v in zip(self.bases, values):
                if field.mul(scalar, field.power(base, coordinate)) != v:
                    raise ArithmeticError("inconsistent scaled sample")
            return dict(coordinate=coordinate, scalar=scalar, constant=False, **stats)
        raise ArithmeticError("no coordinate fits the projected ratio")


def _example():
    k, F = Binary(0x11B), Binary.first(64)
    quotient = Quotient(Curve(k, 0, 2), (84, 233), D, (32, 44))
    root = embed_root(k.modulus, F)
    emb = [evaluate_binary(x, root, F) for x in range(Q)]
    alpha = Polynomials(F).root_of_split([emb[x] for x in quotient.J.f])
    zs = [emb[z] for z in omega(k, k.sqrt(2), 0)]
    return F, alpha, zs


def _minor(F, alpha, zs, lower):
    """A 56-by-56 determinant check using scalar arithmetic and no Taylor rows."""
    fx = [F.power(alpha, Q**i) for i in range(D)]
    points = zs[:177 - sum(lower)]
    moments = [0] * 255
    for z in points:
        weight = _product(F, (z ^ t for t in points if t != z))
        for root, e in zip(fx, lower):
            weight = F.mul(weight, F.power(z ^ root, 97 + e))
        term = F.inv(weight)
        for j in range(255):
            moments[j] ^= term
            term = F.mul(term, z)
    a = [[moments[(h + HALF * j) % 255] for j in range(56)] for h in range(56)]
    det = 1
    for i in range(56):
        pivot = next((j for j in range(i, 56) if a[j][i]), None)
        if pivot is None:
            raise ArithmeticError("singular comparison minor")
        a[i], a[pivot] = a[pivot], a[i]
        det = F.mul(det, a[i][i])
        inv = F.inv(a[i][i])
        for j in range(i + 1, 56):
            coeff = F.mul(a[j][i], inv)
            for t in range(i + 1, 56):
                a[j][t] ^= F.mul(coeff, a[i][t])
    return f"{det:016x}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minors", action="store_true", help="verify 14 scalar determinants too")
    args = parser.parse_args()
    F, alpha, zs = _example()
    result = dict(modulus=F.modulus, alpha=alpha, samples=len(zs), components={})
    for L in FACTORS:
        dec = Decoder(F, alpha, zs, L)
        records = []
        for coordinate in (0, 1, 2, L // 2, L - 1, 0xA51BC3 % L):
            scalar = 0x930B5F11DA870C91 ^ coordinate
            x = coordinate * ((F.order - 1) // L)
            R = {z: F.mul(scalar, F.power(alpha ^ z, x)) for z in zs}
            data = dec.recover(R)
            if (data["coordinate"], data["scalar"]) != (coordinate, scalar):
                raise AssertionError("incorrect synthetic recovery")
            bound = dec.certificate["branch_bound"]
            if data["nodes"] > 2 * bound - 1 or data["lines"] > bound:
                raise AssertionError("branch count exceeds the certificate")
            records.append(data)
        # Damage a non-witness sample, preserving membership in the projected group.
        j = next(i for i in range(1, len(zs)) if i != dec.witness[0])
        R[zs[j]] = F.mul(R[zs[j]], dec.witness[1])
        try:
            dec.recover(R)
        except ArithmeticError:
            pass
        else:
            raise AssertionError("corrupt table accepted")
        result["components"][L] = dict(certificate=dec.certificate, records=records,
                                       corruption_rejected=True)
    if args.minors:
        result["determinants"] = {pairs: [_minor(F, alpha, zs, lower)
                                          for lower in _boxes(pairs)] for pairs in (4, 2)}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
