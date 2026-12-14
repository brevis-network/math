"""Cross-check the packed finite-field operations against scalar elimination."""

from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.binary import Binary
from reference.kernel import back_substitute, echelon
from reference.packed import Packed
from reference.filtered import taylor, transpose


def tests():
    rng = Random(40_61681)
    row_checks = rank_checks = taylor_checks = filtrations = 0
    for bits in (1, 2, 3, 4, 5, 7, 8, 9, 13, 16, 21, 31, 40):
        F = Binary.first(bits)
        for n in (1, 3, 8, 17, 48):
            packed = Packed(F, n)
            for _ in range(3):
                m = rng.randrange(1, n+4)
                rows = [[rng.randrange(F.order) for j in range(n)] for i in range(m)]
                if m > 1:
                    rows[-1] = rows[0].copy()
                z = rng.randrange(F.order)
                big = list(map(packed.pack, rows))
                for a, u in zip(rows, big):
                    assert packed.unpack(u) == a
                    b = [F.mul(z, x) for x in a]
                    assert packed.unpack(packed.scale(u, z)) == b
                    assert packed.product(packed.axpy_table(u), z) == packed.pack(b)
                    row_checks += 1
                p = echelon(F, (a+[0] for a in rows), n)
                inc = list(packed.increases(big))
                assert len(inc) == len(p)
                assert [packed.unpack(w) for w in packed.kernel(big)] == [
                    back_substitute(F, p, n, j) for j in range(n) if j not in p]
                if n < 20:
                    prev = 0
                    for h in range(1, m+1):
                        rank = len(echelon(F, (a+[0] for a in rows[:h]), n))
                        assert (rank > prev) == (h-1 in inc)
                        prev = rank
                        rank_checks += 1
                vec, tr = transpose(packed, big)
                jet = taylor(vec, tr, z)
                zp = [F.power(z, j) for j in range(n)]
                for d in range(n):
                    for j, a in enumerate(rows):
                        u = 0
                        for i in range(d, n):
                            if comb(i, d) % 2:
                                u ^= F.mul(a[i], zp[i-d])
                        assert u == vec.at(jet[d], j)
                        taylor_checks += 1
        for repeat in range(4):
            n = 6
            p = Packed(F, 2*n)
            # Build arbitrary graphs of invertible linear maps via row ops.
            left = [[int(i == j) for i in range(n)] for j in range(n)]
            right = [row.copy() for row in left]
            for _ in range(100):
                i, j = rng.sample(range(n), 2)
                v = rng.randrange(F.order)
                right[i] = [x ^ F.mul(v, y) for x, y in zip(right[i], right[j])]
            matrix = [a+b for a, b in zip(left, right)]
            kernel = p.kernel([p.pack(row) for row in matrix])
            adapted = list(p.degree_basis(kernel, n))
            assert len(adapted) == n
            for u in range(n):
                for v in range(n):
                    columns = u+v+2
                    subrows = (row[:u+1]+row[n:n+v+1]+[0] for row in matrix)
                    dimension = columns-len(echelon(F, subrows, columns))
                    assert sum(d <= u and a <= v for d, a, _ in adapted) == dimension
                    filtrations += 1
    return dict(lane_products=row_checks, prefix_ranks=rank_checks, taylor=taylor_checks,
                degree_pairs=filtrations)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(tests())

