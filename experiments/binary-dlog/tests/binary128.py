"""End-to-end finite test over GF(2^128), using q=256 and a paired table.

A full run needs a GCC-compatible C++17 compiler and NumPy. The --reuse
option loads the saved kernel column. It still checks every transfer row
and every paired label, then solves the two interpolation systems.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt, prod
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from reference.binary import Binary, Polynomials, embed_root, evaluate_binary
from reference.curves import Curve, Quotient

MODULUS = 2**128 + 135
N = 2**128 - 1
L = 67280421310721
SMALL = (3, 5, 17, 257, 641, 65537, 274177, 6700417)
S0 = prod(SMALL)
RECORD = HERE/"binary128.json"


def presentation():
    assert S0*L == N and len(set(SMALL+(L,))) == len(SMALL)+1
    for p in SMALL+(L,):
        assert p % 2 and all(p % j for j in range(3, isqrt(p)+1, 2))
    k, k2, F = Binary(283), Binary(65581), Binary(MODULUS)
    # Check the power basis, the marked fiber, and the reverse isogeny
    # using a separate implementation from the C++ transfer program.
    E = Curve(k, 0, 2)
    R = (34, 138)
    phi = Quotient(E, (131, 174), 16, R)
    assert len(phi.G) == 240 and phi.E1.exact_order(R, 240)
    assert (phi.E1.A, phi.E1.B) == (0, 94) and phi.a4 == 0
    Q = phi.verify_orbit()
    assert Q == (211, 246)
    nu = Quotient(phi.E1, phi.E1.scale(16, R), 15)
    assert nu.E1 == E and nu.a4 == 0 and set(nu.H) == phi.K
    assert set(nu.E.points()) == set(phi.G)
    w, t = embed_root(k2.modulus, F), embed_root(k.modulus, k2)
    small = [evaluate_binary(i, t, k2) for i in range(256)]
    inside = [evaluate_binary(x, w, F) for x in small]
    assert t == 16493 and w == 0x5de72d989819fdbd73b5e20fc14e6bca
    assert [small[i] for i in (2, 94, *R)] == [16493, 53417, 34192, 32384]
    assert small[k.sqrt(k.sqrt(2))] == 789
    f = [inside[a] for a in phi.J.f]
    a = Polynomials(F).root_of_split(f)
    assert a == 0x638d0e9e95b5bfae37ebeb55ac13fe7b
    assert F.power(a, 2**64+1) == inside[k.sqrt(2)]
    assert F.power(2,N) == 1 and all(F.power(2,N//p) != 1 for p in SMALL+(L,))
    assert pow(256,8,L) == L-1
    return F, dict(modulus=hex(MODULUS), alpha=hex(a), W=hex(w), t=hex(inside[2]),
                   quotient_B=phi.E1.B, fiber=phi.J.f, G=len(phi.G), Q=Q, R=R,
                   q=256, d=16, L=L, small=SMALL)


def compile_programs(folder, portable=False):
    for name in ("transfer128", "pairpowers", "paired128"):
        flags = ["-Wall", "-Wextra", "-Wpedantic"]
        if not portable:
            flags.append("-march=native")
        subprocess.run(["g++", "-O3", "-std=c++17", *flags,
                        str(HERE/(name+".cpp")), "-o", str(folder/name)], check=True)


def run_matrix(folder):
    from modular_panel import PrimePanel
    import numpy as np
    output = subprocess.check_output([str(folder/"transfer128"), "build"],
                                     cwd=folder, text=True)
    m, n, free, split = map(int, output.split())
    assert (m, n, free, split) == (8676, 8301, 8164, 8349)
    a = np.fromfile(folder/"transfer", dtype=np.int64).reshape(m,n)
    v, info = PrimePanel(L).kernel(a)
    assert v.shape == (n,1) and info["rank"] == n-1
    assert v[0,0]
    inv = pow(int(v[0,0]), -1, L)
    coord = [int(x)*inv % L for x in v[:,0]]
    return dict(minor=info, vector=coord, nonsplit_orbits=free, split_orbits=split)


def verify_column(folder, saved):
    column = saved["vector"]
    assert len(column) == 8301 and column[0] == 1
    assert all(0 <= j < L for j in column)
    (folder/"solution").write_text(" ".join(map(str, column))+"\n")
    result = subprocess.check_output([str(folder/"transfer128"), "verify"],
                                     cwd=folder, text=True)
    rows, tangents, traces, size = map(int, result.split())
    assert (rows, tangents, traces, size) == (65537, 274, 257, 34848)
    result = subprocess.check_output([str(folder/"pairpowers")], cwd=folder, text=True)
    values, antix, base = result.split()
    assert int(values) == size and int(antix) == 32656
    digest = sha256((folder/"paired-labels").read_bytes()).hexdigest()
    return dict(rows=rows, tangents=tangents, traces=traces, labels=size,
                trace_samples=int(antix), power_base=base, labels_sha256=digest)


def recover(folder, x, scalar):
    # The decoder's only input is the resulting list of field values.
    # Neither the test element nor its logarithm appears in its arguments.
    table = subprocess.check_output([str(folder/"pairpowers"), f"{x:x}", f"{scalar:x}"],
                                    cwd=folder)
    wire = subprocess.run([str(folder/"paired128")], cwd=folder, input=table,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if wire.returncode:
        raise ArithmeticError(wire.stderr.decode("utf-8", errors="replace"))
    t, received = wire.stdout.split()
    assert int(received,16) == scalar and 0 <= int(t) < L
    return int(t)


class SmallPowers:
    """Small prime components only. The large component comes from recovery."""
    def __init__(self, F, p):
        assert p in SMALL
        self.F, self.p = F, p
        self.cofactor = N//p
        self.block = b = isqrt(p)+1
        g = F.power(2, self.cofactor)
        self.stride = F.power(g, -b)
        self.baby = {}
        y = 1
        for i in range(b):
            self.baby[y] = i
            y = F.mul(y,g)

    def coordinate(self, x):
        y, b = self.F.power(x, self.cofactor), self.block
        for i in range(b):
            if y in self.baby:
                return (i*b+self.baby[y]) % self.p
            y = self.F.mul(y, self.stride)
        raise ArithmeticError("inconsistent small component")


def normalize(F, x, large, tables):
    r, M = large, L
    for table in tables:
        p = table.p
        r += M*((table.coordinate(x)-r)*pow(M,-1,p) % p)
        M *= p
    assert 0 <= r < M == N and F.power(2,r) == x
    return r


def least(F, g, h, a, b):
    u = gcd(a,N)
    order = N//u
    assert F.power(g,order) == 1
    if b % u:
        assert F.power(h,order) != 1
        return None, order
    j = b//u * pow(a//u,-1,order) % order if order > 1 else 0
    assert 0 <= j < order and F.power(g,j) == h
    return j, order


def check_targets(folder, F, extra=()):
    targets = [2, 3, 0x84001, 0xf4123aaf5d125afeaa1982c70133b21a,
               0xb549c2893f0a1f883b43bbebe40af71e, 1, F.power(2, N-1),
               F.power(2,3), F.power(2, S0), F.power(2,L)]
    for x in extra:
        if x not in targets:
            targets.append(x)
    assert len(set(targets)) == len(targets)
    tables = [SmallPowers(F,p) for p in SMALL]
    coords = []
    logs = []
    for i, x in enumerate(targets):
        s = F.power(5,i)
        t = recover(folder,x,s)
        coords.append(t)
        logs.append(normalize(F,x,t*pow(coords[0],-1,L) % L,tables))
        print(f"  0x{x:x}  coordinate {t}  log_T {logs[-1]}", flush=True)
    counts = Counter()
    for i in range(len(targets)):
        for j in range(len(targets)):
            answer, order = least(F,targets[i],targets[j],logs[i],logs[j])
            assert all(order % p or F.power(targets[i],order//p) != 1 for p in SMALL+(L,))
            counts["outside" if answer is None else "member"] += 1
    if extra:
        i, j = [targets.index(x) for x in extra]
        e, p = least(F,*extra,logs[i],logs[j])
        print(f"requested pair  exponent {e}  period {p}")
    return dict(inputs=list(map(hex,targets)), logs=logs, coordinates=coords,
                pairs=dict(counts), scalar_base=5)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="save a full fresh calculation")
    parser.add_argument("--reuse", action="store_true", help="reuse the kernel column, recheck every row")
    parser.add_argument("--portable", action="store_true", help="disable target-specific compiler flags")
    parser.add_argument("--pair", type=lambda x:int(x,0), nargs=2, metavar=("BASE","TARGET"))
    args = parser.parse_args()
    if args.save and (args.reuse or args.pair):
        parser.error("save only the standard full experiment")
    if args.pair and not all(0 < v <= N for v in args.pair):
        parser.error("use nonzero 128-bit field elements")
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    os.environ.setdefault("OPENBLAS_NUM_THREADS","4")
    os.environ.setdefault("OMP_NUM_THREADS","4")
    start = monotonic()
    F, parameters = presentation()
    with TemporaryDirectory(prefix="binary128-") as tmp:
        folder = Path(tmp)
        compile_programs(folder, args.portable)
        if args.reuse:
            saved = json.loads(RECORD.read_text())["matrix"]
        else:
            saved = run_matrix(folder)
        certificate = verify_column(folder, saved)
        print(f"verified {certificate['rows']} equations, {certificate['labels']} labels,"
              f" elapsed {monotonic()-start:.2f}s", flush=True)
        answers = check_targets(folder,F,args.pair or ())
    report = dict(parameters=parameters, matrix=saved, certificate=certificate, answers=answers)
    raw = json.dumps(report,indent=2)+"\n"
    if args.save:
        RECORD.write_text(raw,encoding="utf-8")
    elif not args.pair:
        assert json.loads(raw) == json.loads(RECORD.read_text())
    print(answers["pairs"],f"elapsed {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()

