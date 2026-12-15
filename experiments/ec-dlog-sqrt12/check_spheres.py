#!/usr/bin/env python3
"""Test the integer isolation argument without a group or an elliptic curve."""

from collections import defaultdict
from math import isqrt


def vectors(B, k, cap):
    """Enumerate all vectors of length k with squared norm at most cap."""
    if k == 0:
        yield (), 0, 0
    else:
        radius = isqrt(cap)
        for x in range(-radius, radius + 1):
            for tail, val, sq in vectors(B, k - 1, cap - x * x):
                yield (x,) + tail, x + B * val, x * x + sq


def balanced(B, k, t):
    out = []
    for _ in range(k):
        h = (B - 1) // 2
        x = (t + h) % B - h
        out.append(x)
        t = (t - x) // B
    if t != 0:
        raise ArithmeticError("out of range")
    return tuple(out)


def check_family(B, a, k):
    power = B**k
    radius = power // 2
    cap = a * (B - 1) ** 2 // 4
    reps = defaultdict(list)
    for tup, value, norm in vectors(B, k, cap):
        reps[value].append((norm, tup))
    for value in range(-radius, radius + 1):
        x = balanced(B, k, value)
        j = sum(v * v for v in x)
        if (j, x) not in reps[value]:
            raise ArithmeticError("missing balanced vector")
        if any(sq < j + 2 for sq, other in reps[value] if other != x):
            raise ArithmeticError("insufficient gap")
    tested = 0
    low = 8 * a * power
    high = min(B**a, low * B)
    for order in (low + 1, low + 3, high - 2, high - 1):
        if order % 2 == 0 or not low <= order < high:
            continue
        A = (order + radius) // power
        center = power * A
        if not (4 * a <= A <= 8 * a * B + 1):
            raise ArithmeticError("missing center")
        if not (0 < center + min(reps) and center + max(reps) < 2 * order):
            raise ArithmeticError("order interval")
        if max(reps) - min(reps) >= order:
            raise ArithmeticError("search interval")
        for value in range(-radius, radius + 1):
            # Each of the distinct residues covered by the span may be a target.
            eligible = [i for i in reps if (i - value) % order == 0]
            if eligible != [value]:
                raise ArithmeticError("unexpected second representative")
            tested += 1
    return power, tested


def main():
    cases = [(3, 6, 1), (3, 6, 2), (5, 6, 2), (5, 6, 3), (7, 5, 3), (9, 4, 2)]
    tot = [check_family(*args) for args in cases]
    print("PASS  Integer sphere families", len(tot))
    print("      Balanced integers", sum(t[0] for t in tot))
    print("      Target residue checks", sum(t[1] for t in tot))


if __name__ == "__main__":
    main()
