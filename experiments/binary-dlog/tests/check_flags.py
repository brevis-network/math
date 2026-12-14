"""Read binary coordinates by the two optimal product-and-test trees.

Run from the project root with python3 -BS tests/check_flags.py.
The triangular table is independent of the target. Only coordinate
recovery is tested. No logarithm table or logarithm solver is used.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.binary import Binary


def flag_table(k, basis):
    current = basis[:]
    table = []
    while current:
        table.append(current)
        c = current[0]
        assert c
        current = [k.mul(v, v ^ c) for v in current[1:]]
    return table


def read_flags(k, table, x):
    d = len(table)
    values = [x]
    for row in table[:-1]:
        z = values[-1]
        values.append(k.mul(z, z ^ row[0]))
    assert len(values) - 1 == d - 1
    word = 0
    for i in reversed(range(d)):
        y = 0
        for j in range(i+1, d):
            if (word >> j) & 1:
                y ^= table[i][j-i]
        if y != values[i]:
            word |= 1 << i
    return word


def read_traces(k, probes, x):
    powers = [x]
    for _ in range(k.bits-1):
        powers.append(k.square(powers[-1]))
    word = 0
    for i, row in enumerate(probes):
        y = 0
        for a, b in zip(row, powers, strict=True):
            y ^= k.mul(a, b)  # fixed scalar multipliers in this model
        assert y in (0, 1)
        word |= y << i
    return word


def check(d):
    k = Binary.first(d)
    for variant in (0, 1):
        # Both families are triangular binary bases.
        basis = [(1 << i) ^ (variant * ((1 << i)-1)) for i in range(d)]
        table = flag_table(k, basis)
        assert sum(map(len, table)) == d*(d+1)//2
        dual = {}
        for a in range(k.order):
            row = sum(k.trace(k.mul(a, b)) << i for i, b in enumerate(basis))
            dual[row] = a
        assert len(dual) == k.order
        probes = [[k.power(dual[1 << i], 1 << j) for j in range(d)] for i in range(d)]
        for w in range(k.order):
            x = 0
            for i, b in enumerate(basis):
                if (w >> i) & 1:
                    x ^= b
            assert read_flags(k, table, x) == read_traces(k, probes, x) == w
    return 2*k.order


if __name__ == "__main__":
    print("Two bases per degree, all words including zero.")
    print("Paired coordinate checks:", sum(check(i) for i in range(1, 11)))
