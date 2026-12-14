"""Exact tests of scalar readout on synthetic systems and small elliptic grids.

Run python3 -BS -Werror tests/check_stationary.py. No factorization or known
logarithms are given to the solver. The determinant and timing bounds are separate.
"""

import sys
from math import gcd, prod
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.adaptive import SecantData
from reference.binary import Binary
from reference.circles import CircleSystem
from reference.curves import Quotient, choose_curve
from reference.stationary import (
    dual_anchor,
    dual_table,
    normalized_preimage,
    pieces,
    readout,
    simultaneous_rows,
    table,
)


def compare(expected, observed, m):
    assert gcd(*expected, m) == gcd(*observed, m) == 1
    assert all((x*v-y*u) % m == 0 for x, y in zip(expected, observed, strict=True)
               for u, v in zip(expected, observed, strict=True))


def run(mats, w, psi, width, m, expected):
    parts = list(pieces(mats, w, psi, width, m))
    assert prod(p.modulus for p in parts) == m
    for p in parts:
        assert p.labels[p.anchor] == 1
        assert all((expected[p.anchor]*p.labels[i]-x) % p.modulus == 0 for i, x in enumerate(expected))
    res = table(mats, w, psi, width, m)
    compare(expected, res, m)
    # Erase all higher precision before entering the dual solve.
    reduced = [[{j: x % m for j, x in row.items() if x % m} for row in a] for a in mats]
    compare(expected, dual_table(reduced, psi, width, m), m)
    if width <= 7:
        def minors(y):
            return all((x*v-z*u) % m == 0 for x, z in zip(expected, y, strict=True)
                       for u, v in zip(expected, y, strict=True))
        rows = list(simultaneous_rows(reduced, psi, width, m))
        assert all(minors(y) for y in rows) and gcd(m, *(v for y in rows for v in y)) == 1
        for j, true in enumerate(expected):
            rows = list(simultaneous_rows(reduced, psi, width, m, j))
            assert gcd(m, *(y[j] for y in rows)) == gcd(m, true)
            assert all((true*y[i]-x*y[j]) % m == 0 for y in rows for i, x in enumerate(expected))
            dual = dual_anchor(reduced, psi, width, m, j)
            vals = [sum(psi[i]*v for i, v in row.items()) for row in dual.columns.values()]
            assert gcd(m, *vals) == gcd(m, true)
    return parts


def synthetic():
    rng = Random(141260)
    count = nontrivial = split = 0
    for m in (9, 25, 27, 45, 63, 105, 225, 315, 3**5*5**2*7):
        # Psi=(1,1,0,...) has norm m. The first column points along (1-m,1,0,...).
        expected = [3, 5, 7, 9] if m % 105 else [15, 21, 35, 0]
        for dimension in range(2, 8):
            for _ in range(4):
                # Obscure the distinguished direction by unimodular column operations.
                u = [[int(i == j) for j in range(dimension)] for i in range(dimension)]
                for _ in range(4*dimension):
                    i, j = rng.sample(range(dimension), 2)
                    c = rng.randrange(-5, 6)
                    u[i] = [(x+c*y) % (m*m) for x, y in zip(u[i], u[j], strict=True)]
                mats = []
                for i, a in enumerate(expected):
                    factors = [a*(1-m), a, m if i == 0 else 1]
                    factors += [rng.choice([0, 1, 3, 5, 7, m, 2*m]) for _ in range(dimension-2)]
                    mats.append([{j: f*x % (m*m) for j, x in enumerate(v)} for f, v
                                 in zip(factors, [u[0], *u], strict=True)])
                w = [1, m-1] + [1]*(dimension-1)
                psi = [1, 1] + [0]*(dimension-1)
                parts = run(mats, w, psi, dimension, m, expected)
                count += 1
                nontrivial += any(p.restrictions > 0 for p in parts)
                split += len(parts) > 1
    assert nontrivial > 0 and split > 0
    print(count, "composite systems,", nontrivial, "with active restrictions,", split, "split readouts")
    print("Dual table, all pairwise relations and projected anchor ideals checked")

    # A bad preimage produces a wrong ratio even though it solves the anchor.
    for m in (9, 45, 105, 331):
        mats = [[{0: (1-m)*a}, {0: a}, {1: b}] for a, b in [(1, m), (2, 1)]]
        w, psi = [1, m-1, 1], [1, 1, 0]
        naive = readout(mats, w, 0, {0: 1, 1: 1}, m)
        assert naive[1]*pow(naive[0], -1, m) % m == 1
        answer = table(mats, w, psi, 2, m)
        assert answer == [1, 2]
    print("4 erroneous preimages corrected, including a prime power and a mixed modulus")


def precision():
    # t=(0,1) is in the kernel of the first matrix modulo 3, but no
    # preimage of t modulo 9 is a kernel vector modulo 9.
    for m, d in ((9, 3), (25, 5), (27, 9), (45, 3), (225, 15)):
        mats = [[{0: (1-m)*a}, {0: a}, {1: b}] for a, b in [(1, d), (2, 1)]]
        psi = [1, 1, 0]
        assert all(d*(1+d*r) % m for r in range(m//d))
        for f in (d, m):
            residue = [[{j: v % f for j, v in row.items()} for row in a] for a in mats]
            assert dual_table(residue, psi, 2, f) == [1, 2]

        # The first anchor has a normalized preimage but true scalar zero.
        # Its dual cannot be normalized. The pairing identities hold modulo m^2.
        w = [1, m-1, 1]
        bad = [[{1: 1-m}, {1: 1}, {0: m}], [{0: 1-m}, {0: 1}, {1: -1}]]
        assert normalized_preimage(bad[0], psi, 2, m) == {1: 1}
        run(bad, w, psi, 2, m, [0, 1])
    print("5 nonlifting directions and 5 false primal anchors detected by the dual equations")


def grids(d, modulus):
    q = 16
    qu = Quotient(*choose_curve(Binary.first(4), d, require_four=True), d)
    system = CircleSystem(qu, modulus, 4, single=True, substitute=False)
    data = SecantData(system)
    rs = data.indices
    add = qu.E12.add
    mats = [data.matrix(i) for i in range(len(rs))]
    # The independent reference system uses the full fiber and circle equations.
    scalar, _ = system.project(system.kernel())
    expected = [scalar[add(r, r)] for r in rs]
    parts = run(mats, data.weights, data.psi, len(data.point), modulus, expected)
    print(f"q={q}, d={d}, modulus={modulus}, scalar coordinates={len(rs)}, "
          f"components={[(p.anchor, p.modulus, p.directions) for p in parts]}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    synthetic()
    precision()
    for degree, modulus in ((8, 257), (10, 41), (12, 241), (16, 257*65537), (20, 41*61681)):
        grids(degree, modulus)
