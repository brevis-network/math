"""Test adaptive batches, witnesses, modulus changes and actual elliptic tables.

Run python3 -BS -Werror tests/check_adaptive.py. The tiny field parameters are
chosen for regression testing. They do not give the uniform interpolation bound.
"""

import sys
from collections import Counter
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.adaptive import SecantData, adaptive_tables, select
from reference.binary import Binary
from reference.check import verify_labels
from reference.circles import CircleSystem
from reference.curves import Quotient, choose_curve


def support(modulus, pieces):
    assert pieces and all(1 < d <= modulus and modulus % d == 0 for d, _ in pieces)
    assert all(gcd(a, b) == 1 for (a, _), (b, _) in combinations(pieces, 2))
    assert pow(prod(d for d, _ in pieces), modulus.bit_length(), modulus) == 0


def equivalent(a, b, m):
    assert gcd(m, *a) == gcd(m, *b) == 1
    assert all((x*v-y*u) % m == 0 for x, y in zip(a, b, strict=True)
               for u, v in zip(a, b, strict=True))


def artificial():
    """A cyclic additive group is the test oracle in this part only."""
    rng = Random(73218)
    counts = Counter()
    cases = total = 0
    for m, q, batch in product((9, 15, 27, 35, 45, 105, 175, 1009), (6, 9, 14), (1, 2, 4, 7)):
        n = 2*q+3
        d = [rng.randrange(m) for _ in range(q)]
        d[1] = (d[0]+1) % m
        expected = [(a-d[0]) % m for a in d]
        # Differences of actual coordinates, with zero in the first position.
        projection = [{}]+[{j: 1, 0: -1} for j in range(1, q)]
        grids = []
        for j in range(q):
            # The last two rows imply x_j=d_j*x_q. Other coordinates may be free.
            aux = {q+1+rng.randrange(q): rng.randrange(1, 7)}
            eq = {j: 1, q: -d[j]}
            grids.append([{j: 3, q: -3*d[j]}, aux, {**aux, **eq}])
        columns = [[int(i == j) for i in range(n)] for j in range(n)]
        for _ in range(2*n):
            i, j = rng.sample(range(n), 2)
            c = rng.randrange(-5, 6)
            columns[i] = [(x+c*y) % m for x, y in zip(columns[i], columns[j], strict=True)]
        rng.shuffle(columns)
        columns.extend([columns[0], [0]*n])  # Include redundant columns.
        def group_test(w, z, a, b, mod, v=expected):
            return (v[w]*b-v[z]*a) % mod == 0

        pieces = list(select(m, columns, projection, grids.__getitem__, group_test, batch, counts))
        support(m, pieces)
        for modulus, beta in pieces:
            equivalent(beta, expected, modulus)
        cases += 1
        total += len(pieces)
    for key in ("pivots", "splits", "lost_power", "batches", "pruned", "early", "small"):
        assert counts[key] > 0
    assert counts["witness_grids"] <= 3*counts["group_tests"]
    print("Synthetic", cases, "systems,", total, "terminal branches")
    print(dict(sorted(counts.items())))


def geometric():
    """Use actual powers in the auxiliary field and compare against all equations."""
    total = Counter()
    checked = 0
    for d, m in ((8, 257), (10, 41), (12, 241), (16, 257*65537),
                 (20, 41*61681), (24, 4043309297)):
        qu = Quotient(*choose_curve(Binary.first(4), d, require_four=True), d)
        system = CircleSystem(qu, m, 4, single=True, substitute=False)
        data = SecantData(system)
        counts = Counter()
        results = [list(adaptive_tables(data, batch, counts)) for batch in (1, 2, 4)]
        # The independent full solution is only computed after the adaptive runs.
        _, target = system.project(system.kernel())
        z0 = min(target)
        for pieces in results:
            support(m, pieces)
            for modulus, labels in pieces:
                assert labels.keys() == target.keys() and labels[z0] == 0
                equivalent(list(labels.values()), [target[z]-target[z0] for z in labels], modulus)
                verify_labels(qu, modulus, labels, relative=True)
                checked += 1
        print(f"q=16, d={d}, modulus={m}, samples={len(target)}, "
              f"branches per batch width={[len(result) for result in results]}")
        total.update(counts)
    assert total["pruned"] and total["early"] and total["small"]
    print(checked, "relative tables compared with full elimination and verified in the group")
    print(dict(sorted(total.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    artificial()
    geometric()
