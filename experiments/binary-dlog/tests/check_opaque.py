"""Exhaust the oracle reduction on small fields with nonunique labels."""

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.binary import Binary, evaluate_binary
from reference.opaque import prepare


class Label:
    __slots__ = ("_index",)
    __hash__ = None

    def __init__(self, index):
        self._index = index

    def __eq__(self, other):
        raise AssertionError("element comparison outside the oracle")

    def __bool__(self):
        raise AssertionError("implicit test outside the oracle")


class FieldCalls:
    def __init__(self, k):
        self.field = k
        self.count = 0

    def add(self, a, b):
        self.count += 1
        return Label(a._index ^ b._index)

    def mul(self, a, b):
        self.count += 1
        return Label(self.field.mul(a._index, b._index))

    def equal(self, a, b):
        self.count += 1
        return a._index == b._index

    def inputs(self, g, h, **options):
        self.count = 0
        return prepare(Label(g), Label(h), self.add, self.mul, self.equal, **options)


def check(n):
    k = Binary.first(n)
    oracle = FieldCalls(k)
    counts = Counter()
    for g in range(1, k.order):
        powers, x = {}, 1
        while x not in powers:
            powers[x] = len(powers)
            x = k.mul(x, g)
        assert x == 1
        d = next(i for i in range(1, n+1) if k.power(g, 1 << i) == g)
        subfield = {evaluate_binary(a, g, k) for a in range(1 << d)}
        assert len(subfield) == 1 << d
        for h in range(1, k.order):
            p = oracle.inputs(g, h)
            assert oracle.count == 3*d*d + 17*d - 3
            assert p == oracle.inputs(g, h, cap=d)
            assert p.degree == d and p.inside == (h in subfield)
            assert evaluate_binary(p.modulus, g, k) == 0
            assert evaluate_binary(p.base, g, k) == g
            assert evaluate_binary(p.target, g, k) == (h if p.inside else 1)
            assert 0 < p.target < 1 << d
            result = p.solve()
            assert result.order == len(powers)
            assert result.exponent == powers.get(h)
            assert result.check_powers(k, g, h)
            if h in powers:
                counts["member"] += 1
            elif p.inside:
                counts["outside subgroup"] += 1
            else:
                counts["outside subfield"] += 1
        for a, b, cap in ((0, g, n), (g, 0, n), (g, 1, d-1)):
            try:
                oracle.inputs(a, b, cap=cap)
            except ValueError:
                pass
            else:
                raise AssertionError((a, b, cap))
    assert sum(counts.values()) == (k.order - 1)**2
    return counts


if __name__ == "__main__":
    total = Counter()
    for degree in range(1, 7):
        row = check(degree)
        total.update(row)
        print(degree, dict(row))
    assert sum(total.values()) == 5214
    print("All 5214 pairs passed", dict(total))
