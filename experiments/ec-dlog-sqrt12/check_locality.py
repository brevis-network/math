#!/usr/bin/env python3
"""An exact, finite test of the handoff in Section 10, including the auxiliary CRT.

Work in R = (Z/9)[u]/(u^2+1). A child process receives just the data at a
single node, with no coefficient arrays. It evaluates a toy instance of
(10.1) by two auxiliary integer polynomials, interpolates in a new variable
and reconstructs by signed CRT. To test only the algebra, the tiny phase
sums are enumerated exactly in place of numerical Fourier inversion.
"""

from itertools import product
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys


def add(a, b):
    return (a[0] + b[0]) % 9, (a[1] + b[1]) % 9


def mul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v) % 9, (x * v + y * u) % 9


def power(a, n):
    assert n >= 0
    v = (1, 0)
    while n:
        if n & 1:
            v = mul(v, a)
        a = mul(a, a)
        n //= 2
    return v


def inv(a):
    x, y = a
    b = pow(x * x + y * y, -1, 9)
    return x * b % 9, -y * b % 9


def generator_table(p):
    for g in range(2, p):
        values = [pow(g, j, p) for j in range(p - 1)]
        if len(set(values)) == p - 1:
            return values, {v: i for i, v in enumerate(values)}
    raise ArithmeticError("no primitive root")


def interpolate(xs, ys, p):
    """Newton divided differences, then monomial coefficients modulo p."""
    c = ys[:]
    for width in range(1, len(xs)):
        for j in range(len(xs) - 1, width - 1, -1):
            c[j] = (c[j] - c[j - 1]) * pow(xs[j] - xs[j - width], -1, p) % p
    result = [c[-1]]
    for i in range(len(xs) - 2, -1, -1):
        a = [c[i]] + result
        for j, r in enumerate(result):
            a[j] = (a[j] - xs[i] * r) % p
        result = a
    return result


def reduce_coefficients(coeffs):
    # u^(j+2) = -u^j. Sum even and odd coefficients separately.
    return tuple(
        sum((-1) ** (j // 2) * coeffs[j] for j in range(i, len(coeffs), 2)) % 9 for i in (0, 1)
    )


def at_node(data):
    """No coefficient arrays or order of truncation occur in the interface."""
    assert set(data) == {"lambda", "U", "Uprime", "shift", "C", "weights", "cuts"}
    lam = tuple(data["lambda"])
    C, J = data["C"], data["shift"]
    assert J == C * C + 1
    bases = [tuple(data["U"]), tuple(data["Uprime"]), inv(lam), lam]
    if (0, 0) in bases:
        return (0, 0)
    # P_1=binom(y,2) and P_2=x, with b_2=lambda^(-1).
    weights = data["weights"]
    assert all(0 <= w < 9 for w in weights)
    W = 6 * J
    deg = W
    size = (2 * C + 1) ** 2 * 9 * 18**W
    crt = [[0] * (deg + 1) for _ in range(2)]
    modulus = 1
    p = deg + 4 + 2
    while modulus <= 2 * size:
        p += 1
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        vals, logs = generator_table(p)
        xs = []
        ys = [[], []]
        for t in range(p):
            vs = [(a + t * b) % p for a, b in bases]
            if 0 in vs:
                continue
            xs.append(t)
            a, b, c, d = (logs[v] for v in vs)
            for side, cut in enumerate(data["cuts"]):
                total = 0
                for x, y in product(range(-C, C + 1), repeat=2):
                    r = x * x + y * y
                    if r >= len(weights) or x < cut:
                        continue
                    phase = (y * (y - 1) // 2 + J) * a + J * b + (x + J) * c + J * d
                    phase += ((p - 1) // 2) * (x + y + side)
                    total += (weights[r] % p) * vals[phase % (p - 1)]
                ys[side].append(total % p)
            if len(xs) == deg + 1:
                break
        assert len(xs) == deg + 1
        multiplier = pow(modulus, -1, p)
        for side in (0, 1):
            zs = interpolate(xs, ys[side], p)
            for i, z in enumerate(zs):
                prev = crt[side][i]
                crt[side][i] += modulus * ((z - prev) * multiplier % p)
        modulus *= p
    outputs = []
    for row in crt:
        signed = [a if 2 * a <= modulus else a - modulus for a in row]
        assert sum(map(abs, signed)) <= size
        outputs.append(reduce_coefficients(signed))
    return add(*outputs)


def packet(w, lam, k):
    """Form V=1+wt and its inverse, both as degree-k representatives."""
    u = [(1, 0), w] + [(0, 0)] * (k - 1)
    v = [(1, 0)]
    for _ in range(k):
        v.append(mul(v[-1], (-w[0], -w[1])))

    def evaluate(coeffs):
        a = (0, 0)
        for h in reversed(coeffs):
            a = add(mul(lam, a), h)
        return a

    payload = {
        "lambda": lam,
        "U": evaluate(u),
        "Uprime": evaluate(v),
        "shift": 5,
        "C": 2,
        "weights": [v % 9 for v in (3, -14, 1, 0, 7)],
        "cuts": [-1, 1],
    }
    return json.dumps(payload, separators=(",", ":")).encode("ascii")


def reference(w, lam, wrong_inverse=False):
    # Evaluate the ordinary positive polynomials for k=2 directly.
    # The difference of indicators leaves x=-1,0. Here E=-x >= 0.
    t = mul(w, lam)
    u = add((1, 0), t)
    v = add(add((1, 0), (-t[0], -t[1])), mul(t, t))
    if wrong_inverse:
        v = inv(u)
    value = (0, 0)
    for x in (-1, 0):
        for y in range(-2, 3):
            r = x * x + y * y
            if r > 4:
                continue
            sign = -1 if (x + y) % 2 else 1
            weight = (3, -14, 1, 0, 7)[r]
            first = mul(power(u, 5 + y * (y - 1) // 2), power(v, 5))
            value = add(value, mul(mul((sign * weight, 0), first), power(lam, -x)))
    return value


def main():
    # Every unit has order dividing 24. For k=218 instead of 2, the new
    # geometric tail consists of nine equal 24-term blocks and vanishes.
    units = [a for a in product(range(9), repeat=2) if a[0] % 3 or a[1] % 3]
    assert len(units) == 72 and all(power(a, 24) == (1, 0) for a in units)
    tested = zero = nonunit = wrong = 0
    for w in ((2, 0), (0, 1)):
        for lam in units:
            short = packet(w, lam, 2)
            assert short == packet(w, lam, 218)
            proc = subprocess.run(
                [sys.executable, "-IBS", str(Path(__file__).resolve()), "--node"],
                input=short,
                stdout=subprocess.PIPE,
                check=True,
            )
            result = tuple(json.loads(proc.stdout))
            assert result == reference(w, lam)
            tested += 1
            u = tuple(json.loads(short)["U"])
            if u == (0, 0):
                zero += 1
            elif not (u[0] % 3 or u[1] % 3):
                nonunit += 1
            elif result != reference(w, lam, wrong_inverse=True):
                wrong += 1
    assert tested == 144 and zero and nonunit and wrong
    print("PASS ", tested, "independent node calls with identical packets for k=2 and k=218")
    print("     ", zero, "zero and", nonunit, "nonzero nonunit values of U")
    print("     ", wrong, "wrong results when replacing Uprime by the inverse of U")


if __name__ == "__main__":
    if sys.argv[1:] == ["--node"]:
        print(json.dumps(at_node(json.load(sys.stdin))))
    else:
        main()
