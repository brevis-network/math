"""A 40-bit finite calculation from the circle systems to full answers.

By default rebuild the single grid, certify its rank, check all of its
equations, and recover the test logarithms. Use --both-grids to repeat
the larger calculation or --reuse-grid for a fast rerun from stored
labels. Use --all-large
for a much longer pass over every one of the 61,681 large components.
No file with previously calculated logarithms is used in the default run.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from reference.binary import Binary, Polynomials, embed_root, evaluate_binary
from reference.curves import Curve, Quotient
from reference.filtered import Filtered
from reference.interpolate import omega
from reference.solve import Result, combine_components, strip_primes

Q = 256
D = 5
L = 61681
M = (1 << 40)-1
S0 = M//L
MODULUS = 0x10000000039
FILE = HERE/"binary40_results.json"
SINGLE_FILE = HERE/"binary40_single.json"
LONG_FILE = HERE/"binary40_all.json"


def small_fields():
    """Match the C++ field encodings and independently construct the isogeny."""
    k, K = Binary(283), Binary(65581)
    root = embed_root(k.modulus, K)
    emb = [evaluate_binary(x, root, K) for x in range(Q)]
    assert root == 16493
    E = Curve(k, 0, 2)
    generator_H = (89, 152)
    marked = (33, 100)
    qu = Quotient(E, generator_H, D, marked)
    assert qu.verify_orbit() == (183, 246)
    assert len(qu.G) == 240 and len(qu.T) == len(qu.T1) == 274
    assert qu.E1.exact_order(qu.R, 240)
    assert (qu.E1.A, qu.E1.B) == (0, 229)
    assert [emb[z] for z in (E.B, qu.E1.B, *marked)] == [16493, 63493, 50684, 10451]
    assert qu.J.f == [6, 62, 50, 231, 33, 1]
    # The lift and the reduction of the norm, using the actual small point counts.
    u = -16
    lift = (u - (u**D-1)*pow(D*u**(D-1), -1, L**2)) % (L**2)
    norm = (2*(Q-lift**2)*(Q-pow(lift, -2, L**2))*240*274
            * pow(Q**2-1, -1, L**2)) % (L**2)
    assert pow(lift, D, L**2) == 1 and (lift*lift-Q) % L == 0
    assert norm % L == 0 and gcd(norm//L, L) == 1
    return qu, {z: x for x, z in enumerate(emb)}, dict(
        root_k2=root, kernel_generator=generator_H, marked=marked, frobenius=[183, 246],
        modulus=qu.J.f, lift=lift, norm=norm)


def read_grid(folder, ranks, counts, convert, *, single=False):
    raw = [list(map(int, row.split())) for row in (folder/"labels").read_text().splitlines()]
    delta = [list(map(int, (folder/f"solution{i}").read_text().split()))[:138]
             for i in range(len(ranks))]
    index = list(map(int, (folder/"index").read_text().split()))
    assert len(index) == len(set(index)) == 138 and index[0] == Q**2
    assert delta[0][0] == 1 and all(row == delta[0] for row in delta)
    assert sorted(convert[int(x)] for x in (folder/"kernel").read_text().split()) == [89, 183]
    labels = sorted((convert[x], b) for x, b in raw)
    assert len(labels) == 137
    if single:
        assert counts == [[0, 68*257**2, 18632, 16320]]
    else:
        assert counts == [[i, 138*257**2, 108160, 33120] for i in range(2)]
    for blocks in ranks:
        assert sum(b["width"] for b in blocks) == 32794
        assert sum(b["unit_minor"] for b in blocks) == 32793
    return dict(blocks=ranks, plane_counts=counts,
                t1_x=[None] + [convert[x] for x in index[1:]],
                delta=delta[0], labels=labels)


def compute_grid(convert, *, single):
    # NumPy and a C++17 compiler are needed only to rebuild the matrices.
    from grid_hermite import solve
    start = monotonic()
    with TemporaryDirectory(prefix="binary40-") as work:
        folder = Path(work)
        exe = folder/"grid"
        flags = ["-DGRID_SINGLE"] if single else []
        subprocess.run(["g++", "-std=c++17", "-O3", "-DGRID_BINARY40", *flags,
                        "-Wall", "-Wextra", "-Wpedantic", str(HERE/"grid_hermite.cpp"),
                        "-o", str(exe)], check=True)
        def run(op):
            lines = subprocess.check_output([str(exe), op], cwd=folder, text=True).splitlines()
            return [list(map(int, line.split())) for line in lines]
        ranks = []
        for i, m, *widths in run("sample"):
            assert i == len(ranks) and m == 9100 and widths == [8302, 8164, 8164, 8164]
            blocks = []
            for sign, width in enumerate(widths):
                block = solve(folder, i, sign, m, width, 0, L)
                blocks.append(block)
                print("grid", i, "block", sign, "unit minor", block["unit_minor"],
                      "of", width, "elapsed", round(monotonic()-start, 1), flush=True)
            ranks.append(blocks)
        assert len(ranks) == (1 if single else 2)
        counts = run("verify")
        print("full circle checks", counts, flush=True)
        return read_grid(folder, ranks, counts, convert, single=single)


def prepare(qu, grid):
    """Construct the two compatible embeddings into the binary input field."""
    k, F = qu.k, Binary(MODULUS)
    root = embed_root(k.modulus, F)
    emb = [evaluate_binary(x, root, F) for x in range(Q)]
    alpha = Polynomials(F).root_of_split([emb[x] for x in qu.J.f])
    labels = dict(grid["labels"])
    # Compare the second independent quotient implementation on all T points.
    d = dict(zip(grid["t1_x"], grid["delta"]))
    for U in qu.T[1:]:
        V = qu.image(U)
        x = None if V is None else V[0]
        assert labels[U[0]] == (2*3855*(d[x]-d[None])) % L
    zs = omega(k, k.sqrt(2), 0)
    assert sorted(labels) == [0]+zs and len(zs) == 136
    samples = {emb[z]: labels[z] for z in zs}
    dec = Filtered(F, 16, D, alpha, list(samples), L)
    assert len(dec.totals) == 18 and dec.certificate["e"] == 9
    assert dec.certificate["rank"] == 120 and dec.certificate["dim"] == 52
    orders = dec.certificate["orders"]
    assert len(orders) == 10 and all(row == orders[0] for row in orders)
    assert dec.certificate["differences"] == [1, 8, 15]
    # Independent multiplicative checks, performed only after the grid solve.
    base = F.power(alpha, S0*pow(labels[0], -1, L))
    assert base != 1 and F.power(base, L) == 1
    assert all(F.power(alpha ^ emb[z], S0) == F.power(base, b) for z, b in labels.items())
    small, left = strip_primes(M, 2*Q)
    assert left == L
    factors = [p for p, _ in small]+[L]
    witness = F.div(alpha ^ emb[8], alpha ^ emb[2])
    for value in (2, alpha, witness):
        assert F.power(value, M) == 1
        assert all(F.power(value, M//p) != 1 for p in factors)
    details = {k: v for k, v in dec.certificate.items() if k != "orders"}
    details.update(dict(orders=orders[0], root_F=root, alpha=alpha, ratio=witness,
                        base=base, projected_ratio=dec.primitive, totals=dec.totals))
    return dec, samples, small, details


def answer_checks(dec, samples, small):
    F = dec.F
    # The primitive input is T, encoded as 2. Include subgroup elements and 1.
    targets = [2, 3, 0x84001, 0xD0352178E9, 0x19ABFA263B, 0x78D32D044A, 0x14D,
               0x49E8A7BA25, 0x2762100487, 0xAA419D7036, 1]
    targets += [F.power(2, i) for i in (L, S0, M//25, M//41, M-1)]
    assert len(set(targets)) == len(targets) == 16
    records = []
    for i, w in enumerate(targets):
        b = F.power(w, S0)
        R = {z: F.power(b, v) for z, v in samples.items()}
        data = dec.recover(R)
        assert data["scalar"] == 1
        records.append(data)
        # Supplying a different multiplier to the very same decoder.
        if i == 2:
            r = dec.recover({z: F.mul(w, v) for z, v in R.items()})
            assert r["coordinate"] == data["coordinate"] and r["scalar"] == w
            bad = R.copy()
            z = list(R)[-1]
            bad[z] = F.mul(bad[z], 2)
            try:
                dec.recover(bad)
            except ArithmeticError:
                pass
            else:
                raise AssertionError("corrupt table accepted")
    xs = [rec["coordinate"] for rec in records]
    assert gcd(xs[0], L) == 1
    answers = [[combine_components(F, g, h, small, L, xg, xh)
                for h, xh in zip(targets, xs)] for g, xg in zip(targets, xs)]
    logs = [r.exponent for r in answers[0]]
    assert logs[0] == 1 and all(F.power(2, x) == w for x, w in zip(logs, targets))
    assert all(x*xs[0] % L == c for x, c in zip(logs, xs))
    counts = Counter()
    for i, j in product(range(len(targets)), repeat=2):
        # Since T was certified primitive, the true order and least solution
        # also follow from this separate single congruence modulo M.
        a, b = logs[i], logs[j]
        r = gcd(a, M)
        e = M//r
        want = None if b % r else (0 if e == 1 else b//r*pow(a//r, -1, e) % e)
        assert answers[i][j] == Result(want, e)
        counts["member" if want is not None else "outside"] += 1
    print("logs", logs, "pairs", dict(counts), flush=True)
    return dict(targets=targets, records=records, logs=logs, pairs=dict(counts),
                corrupt_rejected=True, unknown_multiplier=True)


def sweep(job):
    dec, step, coord, lo, hi = job
    F = dec.F
    values = {z: F.power(a, lo) for z, a in step.items()}
    scalar = F.power(3, lo)
    histogram = Counter()
    for i in range(lo, hi):
        r = dec.recover(values)
        assert r["scalar"] == scalar and r["coordinate"] == (coord*i) % L
        histogram[(r["kernel_dim"], r["surviving_budgets"], r["degree_matches"],
                   r["exact_division_matches"])] += 1
        for z in values:
            values[z] = F.mul(values[z], step[z])
        scalar = F.mul(scalar, 3)
    return histogram


def sweep_all(dec, samples, unit, jobs):
    """Blind recovery for all projected classes. Multiply each table by 3^i."""
    F = dec.F
    g = F.power(2, S0)
    step = {z: F.mul(3, F.power(g, v)) for z, v in samples.items()}
    histogram = Counter()
    start = monotonic()
    args = ((dec, step, unit, i, min(L, i+80)) for i in range(0, L, 80))
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for bucket in pool.map(sweep, args):
            histogram.update(bucket)
            done = sum(histogram.values())
            if done % 800 == 0 or done == L:
                print("projected classes", done, "/", L, "elapsed", round(monotonic()-start, 1),
                      flush=True)
    assert sum(histogram.values()) == L
    # Save marginal distributions and commit to the joint counts.
    raw = sorted([*k, v] for k, v in histogram.items())
    result = dict(total=L, scalar_base=3, input_base=2,
                  joint_sha256=sha256(json.dumps(raw).encode("ascii")).hexdigest())
    keys = ["kernel_dim", "surviving_budgets", "degree_matches", "exact_division_matches"]
    for j, name in enumerate(keys):
        dist = Counter()
        for r, t in histogram.items():
            dist[r[j]] += t
        result[name] = sorted(dist.items())
    return result


def compare_or_save(file, obj, save):
    body = json.dumps(obj, indent=2)+"\n"
    if save:
        file.write_text(body, encoding="utf-8")
    else:
        assert json.loads(file.read_text(encoding="utf-8")) == json.loads(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="write results instead of comparing")
    parser.add_argument("--reuse-grid", action="store_true", help="read the saved matrix result")
    parser.add_argument("--both-grids", action="store_true",
                        help="repeat with both full grids and compare outputs")
    parser.add_argument("--all-large", action="store_true",
                        help="check all 61681 large-component classes. This takes hours in Python.")
    parser.add_argument("--jobs", type=int, default=4, help="worker processes for --all-large")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    qu, convert, info = small_fields()
    report = FILE if args.both_grids else SINGLE_FILE
    if args.reuse_grid:
        grid = json.loads(report.read_text(encoding="utf-8"))["grid"]
    else:
        grid = compute_grid(convert, single=not args.both_grids)
    dec, samples, small, cert = prepare(qu, grid)
    answers = answer_checks(dec, samples, small)
    result = dict(modulus=MODULUS, L=L, small=small, field=info, grid=grid, certificate=cert,
                  answers=answers)
    compare_or_save(report, result, args.save and not args.reuse_grid)
    if args.both_grids and SINGLE_FILE.exists():
        smaller = json.loads(SINGLE_FILE.read_text(encoding="utf-8"))
        current = json.loads(json.dumps(result))
        for k in ("labels", "delta", "t1_x"):
            assert smaller["grid"][k] == current["grid"][k]
        assert smaller["answers"] == current["answers"]
        print("single-grid and two-grid labels and results agree", flush=True)
    if args.all_large:
        sweep_result = sweep_all(dec, samples, answers["records"][0]["coordinate"], args.jobs)
        compare_or_save(LONG_FILE, sweep_result, args.save)


if __name__ == "__main__":
    main()

