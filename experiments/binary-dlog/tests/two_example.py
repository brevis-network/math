"""Run the q=128 two-polynomial test from the independently computed grid.

The default run checks the 16 grid targets and 512 synthetic tables.
--exhaustive checks every projected class with and without an unknown scalar.
--all-orbits additionally covers the entire exponent space by q-Frobenius.
Only Python 3 and a C++17 compiler are needed after building the grid input.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile
from typing import NamedTuple

FOLDER = Path(__file__).resolve().parent
SOURCE = FOLDER / "grid_hermite_d3_input.json"
Q, L, M = 128, 16513, 2**21 - 1
MODES = ("arbitrary_4", "arbitrary_0", "arbitrary_3",
         "minimum_4", "minimum_0", "minimum_3")


def base_product(a, b):
    """Binary polynomial multiplication followed by division by t^7+t+1."""
    r = 0
    for i in range(7):
        if (b >> i) & 1:
            r ^= a << i
    while r >= Q:
        r ^= 131 << (r.bit_length() - 8)
    return r


BASE = [[base_product(i, j) for j in range(Q)] for i in range(Q)]


def mul(a, b):
    """Independent tower multiplication for table generation and checking."""
    x, y, z = BASE[a & 127], BASE[(a >> 7) & 127], BASE[a >> 14]
    u, v, w = b & 127, (b >> 7) & 127, b >> 14
    r = [x[u], x[v] ^ y[u], x[w] ^ y[v] ^ z[u], y[w] ^ z[v], z[w]]
    for i in (4, 3):
        r[i - 1] ^= r[i]
        r[i - 2] ^= BASE[96][r[i]]
        r[i - 3] ^= BASE[90][r[i]]
    return r[0] | r[1] << 7 | r[2] << 14


def power(a, n):
    if n < 0:
        assert a
        n %= M
    r = 1
    while n:
        if n & 1:
            r = mul(r, a)
        a = mul(a, a)
        n >>= 1
    return r


def trace(a):
    t = 0
    for _ in range(7):
        t ^= a
        a = mul(a, a)
    return t


def check_input(data):
    assert (data["q"], data["d"], data["m"], data["modulus"]) == (Q, 3, L, 131)
    assert data["cubic"] == [90, 96, 1, 1] and data["alpha"] == Q
    assert data["curveB"] == 13 and M == L * 127 and L == 49 * 337
    g = data["targets"][0]
    assert g == data["alpha"] and power(g, M) == 1
    assert all(power(g, M // p) != 1 for p in (7, 127, 337))
    assert len({power(g, Q**i) for i in range(3)}) == 3
    c = power(data["curveB"], Q // 2)
    omega = [z for z in range(1, Q) if trace(z ^ mul(c, power(z, -1))) == 1]
    assert omega == data["zs"] and len(omega) == len(data["labels"]) == 74
    assert 2 * len(omega) + 2 == 150 and 2 * (Q - 1 - len(omega)) + 2 == 108
    assert all(0 <= v < L for v in [*data["labels"], data["label0"]])
    labels = [(v - data["label0"]) % L for v in data["labels"]]
    assert gcd(L, *labels) == 1
    beta = power(g, -1)
    factors = [1 ^ mul(beta, z) for z in omega]
    # Generation by the ratios certifies uniqueness even with unknown lambda.
    ratios = [mul(v, power(factors[0], -1)) for v in factors]
    witnesses = {
        str(p): next(z for z, v in zip(omega, ratios) if power(v, M // p) != 1)
        for p in (7, 127, 337)
    }
    return labels, factors, witnesses


class Trial(NamedTuple):
    x: int
    scalar: int
    rank1: int
    degree1: int
    shift: int
    rank2: int
    degree2: int
    strict: int
    gcd_ok: int


def run_tables(binary, zs, tables, scalars, test_gcd):
    """Pass coordinates and field values only. Scalar checks happen afterwards."""
    with TemporaryFile(mode="w+") as stream:
        print(*zs, file=stream)
        for r in tables:
            assert len(r) == len(zs) and all(0 < t <= M for t in r)
            print(*r, file=stream)
        stream.seek(0)
        command = [binary] + (["--gcd"] if test_gcd else [])
        output = subprocess.check_output(command, stdin=stream, text=True)
    lines = output.splitlines()
    assert len(lines) == len(scalars)
    records = []
    for line, scalar in zip(lines, scalars):
        values = list(map(int, line.split()))
        assert len(values) == 9 * len(MODES)
        trials = [Trial(*values[i:i+9]) for i in range(0, len(values), 9)]
        # The two center-zero runs must recover canonical digits independently.
        x = trials[1].x
        assert 0 <= x < M and trials[1].strict and trials[4].strict
        for t in trials:
            assert (t.x, t.scalar) in ((x, scalar), (-1, 0))
            assert 0 <= t.degree1 <= 48 and 0 <= t.degree2 <= 48
        records.append(trials)

    def span(values):
        a = list(values)
        return [min(a), max(a)]

    results = {}
    for name, column in zip(MODES, zip(*records)):
        results[name] = dict(
            verified=sum(t.x >= 0 for t in column),
            canonical=sum(t.strict for t in column),
            rank1=span(t.rank1 for t in column),
            degree1=span(t.degree1 for t in column),
            rank2=span(t.rank2 for t in column),
            degree2=span(t.degree2 for t in column),
        )
        if test_gcd:
            results[name]["gcd_verified"] = sum(t.gcd_ok for t in column)
    return [row[1].x for row in records], results, records[0]


def dense_minimum(zs, r):
    """Independent Python check with the original 74-by-73 matrix.

    Place all 25 A columns first, then D_1 through D_48. Setting nonpivot
    coordinates to zero uses the shortest prefix spanning the right side.
    """
    matrix = []
    for z, a in zip(zs, r):
        row = []
        for _ in range(25):
            row.append(a)
            a = mul(a, z)
        y = power(z, 8)
        b = y
        for _ in range(48):
            row.append(b)
            b = mul(b, y)
        matrix.append(row + [1])
    pivots = []
    for j in range(73):
        i = len(pivots)
        k = next((k for k in range(i, 74) if matrix[k][j]), None)
        if k is None:
            continue
        matrix[i], matrix[k] = matrix[k], matrix[i]
        inv = power(matrix[i][j], -1)
        pivot = [mul(v, inv) for v in matrix[i]]
        matrix[i] = pivot
        for row in matrix[i+1:]:
            factor = row[j]
            if factor:
                for k in range(j, 74):
                    row[k] ^= mul(factor, pivot[k])
        pivots.append(j)
    assert all(not any(row) for row in matrix[len(pivots):])
    solution = [0] * 73
    for i in reversed(range(len(pivots))):
        j = pivots[i]
        value = matrix[i][-1]
        for k in range(j+1, 73):
            value ^= mul(matrix[i][k], solution[k])
        solution[j] = value
    degree = max([0] + [i-24 for i in range(25, 73) if solution[i]])
    return len(pivots), degree


def check_solver(binary, zs, factors, table, first):
    rank, degree = dense_minimum(zs, table)
    assert rank == 48 + first[0].rank1 and degree == first[4].degree1
    shifted = []
    for t in (first[1], first[4]):
        row = [mul(a, power(f, t.shift)) for a, f in zip(table, factors)]
        r, d = dense_minimum(zs, row)
        assert d == t.degree2
        shifted.append(dict(h=t.shift, rank=r, degree=d))
    # A single altered value can still allow interpolation solutions.
    # The final power check must reject all resulting guesses.
    bad = table[:]
    bad[-1] ^= 1
    assert bad[-1]
    text = " ".join(map(str, zs + bad)) + "\n"
    values = subprocess.check_output([binary], input=text, text=True)
    assert list(map(int, values.split()))[::9] == [-1] * len(MODES)
    return dict(rank=rank, degree=degree, shifted=shifted, corrupt_rejected=True)


def combine(a, b):
    """The CRT representative with residues a mod L and b mod 127."""
    return a + L * ((b - a) * pow(L, -1, 127) % 127)


def grid_targets(binary, data, labels, factors, extra):
    targets = data["targets"] + extra
    assert all(0 < w <= M and power(w, M) == 1 for w in targets)
    tables = [[power(w, 127 * c) for c in labels] for w in targets]
    raw, stats, first = run_tables(binary, data["zs"], tables, [1] * len(tables), True)
    crosscheck = check_solver(binary, data["zs"], factors, tables[0], first)
    for x, r in zip(raw, tables):
        assert x % 127 == 0 and [power(f, x) for f in factors] == r
    large = [x // 127 for x in raw]
    g = targets[0]
    unit = pow(large[0], -1, L)
    # Only the order-127 component uses a small lookup table.
    small = {power(g, i * L): i for i in range(127)}
    assert len(small) == 127
    logs = [combine(v * unit % L, small[power(w, L)]) for w, v in zip(targets, large)]
    assert all(0 <= j < M and power(g, j) == w for w, j in zip(targets, logs))
    # Verify the grid normalization independently, after recovery.
    base = power(g, 127 * unit)
    assert power(g, 127) == power(base, data["label0"])
    assert all(power(g ^ z, 127) == power(base, b)
               for z, b in zip(data["zs"], data["labels"]))
    solvable = impossible = 0
    for u, a in zip(targets, logs):
        h = gcd(a, M)
        order = M // h
        assert power(u, order) == 1
        for w, b in zip(targets, logs):
            if b % h:
                assert power(w, order) != 1
                impossible += 1
            else:
                j = b // h * pow(a // h, -1, order) % order if order > 1 else 0
                assert 0 <= j < order and power(u, j) == w
                solvable += 1
    return dict(targets=targets, raw=raw, reduced=large, logs=logs,
                solvable=solvable, impossible=impossible, trials=stats, dense=crosscheck)


def synthetic(binary, data, factors):
    # The decoder receives none of these exponents or multipliers.
    rng = Random(20261213)
    edge = [0, 1, 7, 8, 15, 16, 127, 128, 129, Q**2, Q**2 - 1, M // 2]
    xs = edge + [M - 1 - x for x in edge]
    xs += [rng.randrange(M) for _ in range(512 - len(xs))]
    scalars = [rng.randrange(1, M + 1) for _ in xs]
    rows = ([mul(b, power(f, x)) for f in factors] for x, b in zip(xs, scalars))
    raw, results, _ = run_tables(binary, data["zs"], rows, scalars, True)
    assert raw == xs
    return dict(queries=len(xs), distinct_scalars=len(set(scalars)), trials=results)


def projected(binary, data, labels, reference):
    """Independently decode g^j for every projected class j, twice."""
    g = data["targets"][0]
    ratios = [power(g, 127 * c) for c in labels]

    def tables(scalars):
        r = [1] * len(labels)
        for b in scalars:
            yield r if b == 1 else [mul(b, v) for v in r]
            r = [mul(v, t) for v, t in zip(r, ratios)]
        assert r == [1] * len(labels)

    plain = [1] * L
    raw, stats, _ = run_tables(binary, data["zs"], tables(plain), plain, True)
    assert raw[1] == reference and all(x % 127 == 0 for x in raw)
    unit = pow(reference // 127, -1, L)
    projections = [x // 127 * unit % L for x in raw]
    assert projections == list(range(L))
    hidden = Random(12816513).sample(range(2, M + 1), L)
    scaled, other, _ = run_tables(binary, data["zs"], tables(hidden), hidden, False)
    assert scaled == raw
    # The large component is invariant under j -> j+k*L. Test each CRT lift.
    lifts = 0
    for j, a in enumerate(projections):
        for k in range(127):
            t = j + k * L
            assert combine(a, t % 127) == t
            lifts += 1
    assert lifts == M
    digest = sha256(b"".join(x.to_bytes(4, "little") for x in raw)).hexdigest()
    return dict(classes=len(raw), raw_sha256=digest, plain=stats,
                distinct_hidden_scalars=len(set(hidden)), scaled=other, crt_lifts=lifts)


def orbits(binary, data, jobs):
    """Check the least member of every orbit under x -> 128*x mod M."""
    header = " ".join(map(str, data["zs"])) + "\n"
    parts = 16 * jobs

    def block(i):
        args = [binary, "--orbit-block", str(i * M // parts), str((i + 1) * M // parts)]
        values = subprocess.check_output(args, input=header, text=True)
        return list(map(int, values.split()))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        totals = [sum(group) for group in zip(*pool.map(block, range(parts)))]
    singles, triples, va, ca, vm, cm = totals
    count = singles + triples
    assert singles == 127 and singles + 3 * triples == M
    assert va == ca == vm == cm == count
    return dict(singletons=singles, triples=triples, representatives=count,
                covered=singles + 3 * triples, arbitrary_canonical=ca, minimum_canonical=cm)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--all-orbits", action="store_true", help="includes --exhaustive")
    parser.add_argument("--jobs", type=int, default=4, help="parallel orbit blocks")
    parser.add_argument("--target", action="append", type=lambda s: int(s, 0),
                        default=[], help="append a nonzero tower-encoded target")
    parser.add_argument("--save", nargs="?", type=Path,
                        const=FOLDER / "two_example_results.json")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without python -O so all independent assertions are active")
    if not 1 <= args.jobs <= M // 16:
        parser.error("invalid number of workers")
    if not all(0 < w <= M for w in args.target):
        parser.error("targets must be nonzero 21-bit integers")
    source = SOURCE.read_bytes()
    data = json.loads(source)
    labels, factors, witnesses = check_input(data)
    result = dict(input_sha256=sha256(source).hexdigest(), generation_witness_z=witnesses)
    with TemporaryDirectory(prefix="two-polynomial-") as tmp:
        binary = Path(tmp) / "test"
        subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Wpedantic",
                        str(FOLDER / "two_example.cpp"), "-o", binary], check=True)
        grid = grid_targets(binary, data, labels, factors, args.target)
        result["grid"] = grid
        print("verified grid logs", grid["logs"], flush=True)
        print("ordered pairs", grid["solvable"], "solvable,", grid["impossible"], "outside")
        result["synthetic"] = synthetic(binary, data, factors)
        print("synthetic tables verified", result["synthetic"]["queries"], flush=True)
        if args.exhaustive or args.all_orbits:
            result["projected"] = projected(binary, data, labels, grid["raw"][0])
            print("all projected classes verified twice", L, flush=True)
        if args.all_orbits:
            result["orbits"] = orbits(binary, data, args.jobs)
            print("Frobenius orbit check", result["orbits"])
    if args.save:
        args.save.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
