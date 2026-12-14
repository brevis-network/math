"""Solve the two circle systems, check every plane, and recover the test logs.

Use Python 3 with NumPy and a C++17 compiler. Neither the grid construction
nor the linear solver reads a supplied logarithm. Run with --save to write a
compact result file and --exhaustive for the extended Hermite check.
"""

import argparse
from hashlib import sha256
import json
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
os.environ.setdefault("OMP_NUM_THREADS", "4")
import numpy as np

from hecke_hermite_run import BinaryField, reconstruct
from hecke_hermite_decode import decode

folder = Path(__file__).resolve().parent
q, d, L = 128, 6, 16513


def red(a, modulus=L):
    return (a.astype(np.int64) % modulus).astype(np.float64)


def inverse_minor(A, modulus=L):
    """Unit-pivot block elimination, adapted from hecke_whittaker_mixed.py.

    Return indices I and an inverse B of A[I]. All products use integers
    with exact binary64 representation. No factorization of L is involved.
    """
    def reduce(x):
        return red(x, modulus)
    m, n = A.shape
    if n == 1:
        pivot = next((i for i, v in enumerate(A[:, 0]) if gcd(int(v), modulus) == 1), None)
        if pivot is None:
            raise ArithmeticError(f"no unit pivot among {m} entries")
        inverse = pow(int(A[pivot, 0]), -1, modulus)
        return np.array([pivot]), np.array([[float(inverse)]])
    b = n // 2
    I, B = inverse_minor(A[:, :b], modulus)
    mask = np.ones(m, dtype=bool)
    mask[I] = False
    remaining = np.flatnonzero(mask)
    U = reduce(B @ A[I, b:])
    S = reduce(A[remaining, b:] - A[remaining, :b] @ U)
    J, C = inverse_minor(S, modulus)
    J = remaining[J]
    D = reduce(C @ reduce(A[J, :b] @ B))
    out = np.empty((n, n), dtype=np.float64)
    out[:b, :b] = reduce(B + U @ D)
    out[:b, b:] = reduce(-(U @ C))
    out[b:, :b] = reduce(-D)
    out[b:, b:] = C
    return np.concatenate([I, J]), out


def solve(path, mode, sign, m, width, fixed, modulus=L):
    """Fix one coordinate of the invariant block. Other blocks are injective."""
    def reduce(x):
        return red(x, modulus)
    filename = path / f"matrix{mode}{sign}"
    matrix = np.fromfile(filename, dtype=np.uint16).reshape(m, width).astype(np.float64)
    assert 0 <= matrix.min() and matrix.max() < modulus
    assert width * (modulus-1)**2 + modulus < 2**53
    if sign == 0 and fixed != 0:
        matrix[:, [0, fixed]] = matrix[:, [fixed, 0]]
    A = matrix[:, 1:] if sign == 0 else matrix
    n = A.shape[1]
    I, B = inverse_minor(A, modulus)
    assert len(set(I)) == n
    # Check the minor identity anew and record an index digest.
    for i in range(0, n, 256):
        block = reduce(A[I[i:i+256]] @ B)
        t = np.arange(len(block))
        block[t, i+t] -= 1
        assert not block.any()
    digest = sha256(I.astype("<u2").tobytes()).hexdigest()
    if sign == 0:
        vector = np.concatenate([[1], reduce(B @ (-matrix[I, 0]))])
        assert not reduce(matrix @ vector).any()
        if fixed != 0:
            vector[[0, fixed]] = vector[[fixed, 0]]
        (path / f"solution{mode}").write_text(" ".join(map(str, map(int, vector))) + "\n")
    return {"width": width, "unit_minor": n, "rows_sha256": digest}


def build(path, extension_degree=6):
    assert extension_degree in (3, 6)
    columns = 70 if extension_degree == 6 else 76
    fixed = 0 if extension_degree == 6 else 1
    start = monotonic()
    exe = path / "grid"
    flags = ["-std=c++17", "-O3", "-Wall", "-Wextra", "-Wpedantic"]
    if extension_degree == 3:
        flags.append("-DGRID_D3")
    subprocess.run(["g++", *flags, str(folder / "grid_hermite.cpp"), "-o", str(exe)], check=True)
    def run(stage):
        stdout = subprocess.check_output([str(exe), stage], cwd=path, text=True)
        return [list(map(int, row.split())) for row in stdout.splitlines()]
    samples = run("sample")
    result = []
    for mode, m, *widths in samples:
        assert len(widths) == 4 and mode == len(result)
        blocks = []
        for sign, width in enumerate(widths):
            block = solve(path, mode, sign, m, width, fixed)
            print("system", mode, "character", sign, "unit minor", block["unit_minor"],
                  "of", width, "columns", f"({monotonic()-start:.2f}s)", flush=True)
            blocks.append(block)
        result.append(dict(sample_size=m, blocks=blocks))
    for mode, rows, repeated, tangents in run("verify"):
        result[mode].update(rows=rows, repeated=repeated, tangents=tangents)
        print("system", mode, "verified", rows, "equations,", repeated,
              "with repeated points,", tangents, "tangent", flush=True)
    labels = dict(tuple(map(int, row.split())) for row in (path / "labels").read_text().splitlines())
    values = [list(map(int, (path / f"solution{i}").read_text().split()))[:columns] for i in (0, 1)]
    assert values[0] == values[1]
    assert sum(x["rows"] for x in result) == 2*columns*129**2
    kernel = list(map(int, (path / "kernel").read_text().split()))
    index = list(map(int, (path / "index").read_text().split()))
    assert len(set(index)) == len(values[0]) == columns and index[0] == q*q
    return result, index, values[0], labels, kernel


def fiber_root(F, B, marked_x, kernel):
    """Find the least power-basis x-coordinate above the marked point.

    Clear denominators from x + sqrt(B)/x + sum_v x*v/(x+v)^2.
    Split off a linear factor using absolute trace and polynomial gcds,
    then recover all six roots by Frobenius. The only large-field
    operations used here are binary polynomial arithmetic.
    """
    mul, power = F.mul, F.power

    def monic(a):
        if not a or a[-1] == 1:
            return a
        h = power(a[-1], -1)
        return [mul(z, h) for z in a]

    def trim(a):
        while a and not a[-1]:
            a.pop()
        return a

    def add(a, b):
        c = a[:] + [0] * max(0, len(b)-len(a))
        for j, v in enumerate(b):
            c[j] ^= v
        return trim(c)

    def product(a, b):
        c = [0] * (len(a)+len(b)-1)
        for i, v in enumerate(a):
            for j, w in enumerate(b):
                if v and w:
                    c[i+j] ^= mul(v, w)
        return trim(c)

    def remainder(a, b):
        assert b[-1] == 1
        a = a[:]
        while len(a) >= len(b):
            k = len(a)-len(b)
            v = a[-1]
            for j, w in enumerate(b):
                a[k+j] ^= mul(v, w)
            trim(a)
        return a

    def common(a, b):
        a, b = monic(a), monic(b)
        while b:
            a, b = b, monic(remainder(a, b))
        return a

    assert len(kernel) == 2
    factors = [[mul(v, v), 0, 1] for v in kernel]
    f = product([power(B, q//2), marked_x, 1], product(*factors))
    for i, v in enumerate(kernel):
        f = add(f, product([0, 0, v], factors[1-i]))
    assert len(f) == d+1
    h = f
    for i in range(42):
        t, trace = [0, 1 << i], []
        for _ in range(42):
            trace = add(trace, t)
            t = remainder(product(t, t), h)
        h0 = common(h, trace)
        if 1 < len(h0) < len(h):
            h = h0
            if len(h) == 2:
                break
    assert len(h) == 2
    roots = {power(h[0], q**j) for j in range(d)}
    assert len(roots) == d and all(not remainder(f, [x, 1]) for x in roots)
    return min(roots)


def lift_y(F, B, x):
    """Solve t^2+t=x+B/x^2 over the binary power basis and put y=x*t."""
    basis = {}
    for i in range(42):
        v = 1 << i
        a = F.mul(v, v) ^ v
        while a:
            j = a.bit_length()-1
            if j not in basis:
                basis[j] = a, v
                break
            a ^= basis[j][0]
            v ^= basis[j][1]
    assert len(basis) == 41
    a, v = x ^ F.mul(B, F.power(x, -2)), 0
    while a:
        j = a.bit_length()-1
        a ^= basis[j][0]
        v ^= basis[j][1]
    return F.mul(x, v)


def construct(labels, kernel):
    """Create the decoder instance from the grid without a reference table."""
    F = BinaryField(4399239010919)
    mul, power = F.mul, F.power
    assert F.size == q**d
    h = power(2, (F.size-1)//(q*q-1))
    embed = [0]
    for i in range(14):
        b = power(h, i)
        embed += [z ^ b for z in embed]
    assert len(set(embed)) == q*q and power(h, 14) == embed[16553 ^ (1 << 14)]
    B, B1 = embed[15511], embed[5135]
    marked = embed[4797], embed[8847]
    kernel = [embed[x] for x in kernel]
    alpha = fiber_root(F, B, marked[0], kernel)

    def on_curve(U, coeff):
        x, y = U
        return mul(y, y) ^ mul(x, y) ^ power(x, 3) ^ coeff == 0

    def add(U, V):
        if U is None:
            return V
        if V is None:
            return U
        x, y = U
        v, w = V
        if x == v and (y != w or not x):
            return None
        s = x ^ mul(y, power(x, -1)) if x == v else mul(y ^ w, power(x ^ v, -1))
        X = mul(s, s) ^ s ^ x ^ v
        return X, mul(s, x ^ X) ^ y ^ X

    y0 = lift_y(F, B, alpha)
    assert on_curve((alpha, y0), B) and on_curve(marked, B1)
    C = power(B, q//2)
    for y in (y0, y0 ^ alpha):
        P = alpha, y
        Q = add((power(alpha, q), power(y, q)), (alpha, alpha ^ y))
        assert all(power(v, q) == v for v in Q)
        assert {Q[0], add(Q, Q)[0]} == set(kernel)
        x1, y1 = P
        V = Q
        for i in range(1, d):
            assert V is not None and (i != 3 or V == (0, C))
            W = add(P, V)
            x1 ^= W[0] ^ V[0]
            y1 ^= W[1] ^ V[1]
            V = add(V, Q)
        assert V is None
        # Normalize the a4 term of the Velu codomain by a constant y shift.
        y1 ^= C ^ kernel[0] ^ kernel[1]
        if (x1, y1) == marked:
            break
    else:
        raise AssertionError("neither lift maps to the marked point")

    by_z = {embed[x]: value for x, value in labels.items()}
    label0 = by_z.pop(0)
    zs = sorted(by_z)
    stride = (F.size-1)//L
    first = next(z for z in zs if gcd(by_z[z], L) == 1)
    base = power(power(alpha ^ first, stride), pow(by_z[first], -1, L))
    assert power(base, L) == 1 and all(power(base, L//p) != 1 for p in (7, 337))
    assert power(alpha, stride) == power(base, label0)
    assert all(power(alpha ^ z, stride) == power(base, by_z[z]) for z in zs)
    g = power(2, (1 << 21) + 1)
    exponents = [1, 123456, 654321, 42, 2026, 1900001, 62599, 1471, 2, 3, 7, 337]
    targets = [power(g, v) for v in exponents]
    targets += [g ^ 1, power(g, 2) ^ g ^ 1, power(g, 19) ^ power(g, 14) ^ 1,
                power(g, 1701) ^ power(g, 32)]
    return dict(q=q, d=d, m=L, alpha=alpha, zs=zs, labels=[by_z[z] for z in zs],
                label0=label0, targets=targets, modulus=F.polynomial,
                curveB=B, quotientB=B1, pointY=y, frobeniusQ=list(Q), marked=list(marked))


def exhaustive(data):
    """Run an independent Hermite call for every projected exponent."""
    F = BinaryField(data["modulus"])
    stride = (F.size-1)//L
    g = data["targets"][0]
    values = [1]
    for _ in range(1, L):
        values.append(F.mul(values[-1], g))
    raw = decode(dict(data, targets=values))
    assert len(raw) == L and all(t % stride == 0 for t in raw)
    inv = pow(raw[1]//stride, -1, L)
    proj = [t//stride*inv % L for t in raw]
    assert proj == list(range(L))
    # For w=g^(j+kL), w^127 depends only on j mod L. Check every CRT lift.
    invL = pow(L, -1, 127)
    count = 0
    for j, v in enumerate(proj):
        for k in range(127):
            expected = j + k*L
            assert v + L*((expected % 127 - v)*invL % 127) == expected
            count += 1
    assert count == (1 << 21)-1
    return dict(queries=len(raw), crt=count,
                raw_sha256=sha256(np.asarray(raw, dtype="<u8").tobytes()).hexdigest())


def compare(data, result):
    # Read the separate Hecke tables only after the log computation.
    other = json.loads((folder / "hecke_hermite_input.json").read_text())
    prior = json.loads((folder / "hecke_hermite_results.json").read_text())
    assert data.keys() == other.keys()
    for key, value in data.items():
        if key == "labels":
            assert value == [q*x % L for x in other[key]]
        else:
            assert value == other[key]
    for key in ["logs", "solvable", "impossible"]:
        assert result[key] == prior[key]
    assert result["reduced"] == [q*x % L for x in prior["reduced"]]
    print("all 69 labels agree with the Hecke table up to the predicted factor", q)
    print("all", len(result["logs"]), "logs agree", result["logs"])
    print(result["solvable"], "verified least logarithms and",
          result["impossible"], "non-membership witnesses")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="grid-hermite-") as tmp:
        systems, index, delta, labels, kernel = build(Path(tmp))
    data = construct(labels, kernel)
    result = reconstruct(data, verbose=args.verbose)
    adaptive = decode(data, verbose=args.verbose, adaptive=True)
    assert result["raw"] == adaptive
    report = dict(systems=systems, anti_x=index, delta=delta, grid_input=data,
                  recovery=result, adaptive_verified=len(adaptive))
    if args.exhaustive:
        print("running Hermite on all", L, "residue classes", flush=True)
        report["exhaustive"] = exhaustive(data)
        print(report["exhaustive"])
    compare(data, result)
    if args.save:
        path = folder / "grid_hermite_results.json"
        path.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
