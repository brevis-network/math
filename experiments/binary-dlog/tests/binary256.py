"""A finite logarithm calculation in GF(2^256).

The two components are Fermat number F7 and the order of GF(2^128)^*.
Both use paired-power interpolation. A fresh run builds both matrices.
Use --reuse to substitute the archived columns and check their equations.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

import binary128 as sub
from factor_certificates import verify_factors
from reference.binary import Binary, evaluate_binary
from reference.curves import Curve, Quotient, neg

HERE = Path(__file__).resolve().parent
RECORD = HERE / "binary256.json"
MODULUS = 2**256 + 0x425
S0, L = 2**128-1, 2**128+1
N = S0*L
ALPHA = 0x3d9b94d975e657f68e9f0108af48ddf251f38dbece4cb6a565261f24ceb56707
W = 0x212a7c5c74262937ec54475141cccca0e9c6cd40f44e828de69feb653a4d2e5c
T128 = 0x3eb106695b05c8abd55c2988283d9f1da69bdb254da449172672838721aefb
P, R = 59649589127497217, 5704689200685129054721
HASH = "87ba109f834f0d756237d71e48028b0b754be546e9343b957b3e4bd13b99237d"


def presentation():
    factors = verify_factors(256)
    assert S0 == sub.N and P*R == L and gcd(S0, L) == 1
    k, K, F = Binary(283), Binary(65581), Binary(MODULUS)
    E = Curve(k, 0, 92)
    r = (34, 30)
    phi = Quotient(E, (35, 191), 32, r)
    E1 = phi.E1
    assert (E1.A, E1.B, phi.a4) == (0, 225, 0)
    assert len(phi.G) == 288 and E1.exact_order(r, 288)
    nu = Quotient(E1, E1.scale(32, r), 9)
    assert nu.E1 == E and nu.a4 == 0 and set(nu.H) == phi.K
    t = 16493
    assert evaluate_binary(k.modulus,t,K) == evaluate_binary(K.modulus,W,F) == 0
    small = [evaluate_binary(i,t,K) for i in range(256)]
    assert [small[i] for i in (92,225,*r,k.sqrt(225))] == [37060,15374,34192,63884,37061]
    inside = [evaluate_binary(x,W,F) for x in small]
    a = ALPHA
    y = 0
    for coeff in reversed(phi.J.f):
        y = F.mul(y,a) ^ inside[coeff]
    assert y == 0 and F.power(a,L) == inside[k.sqrt(92)]
    assert len({F.power(a,256**i) for i in range(32)}) == 32
    # Also check the marked point inside the input field. Insert the
    # embedded translations in the normalized sum defining phi.
    big = Curve(F, 0, inside[92])
    def embed(u):
        return tuple(inside[x] for x in u) if u is not None else None
    def image(u):
        x, y = 0, 0
        for h in phi.H:
            b, c = big.add(u,embed(h))
            x ^= b
            y ^= c
        return x, y
    point = next(u for u in big.fiber(a) if image(u) == embed(r))
    qpoint = tuple(F.power(x,256) for x in point)
    increment = big.add(qpoint, neg(point))
    Q = next(h for h in phi.H if embed(h) == increment)
    assert E.exact_order(Q,32) and Q == (39,206)
    assert F.power(2,N) == 1 and all(F.power(2,N//p) != 1 for p in factors)
    assert all(F.power(a,N//p) != 1 for p in (P,R))
    return F, dict(n=256, modulus=hex(MODULUS), alpha=hex(a), W=hex(W),
                   image_128=hex(T128), image_8=hex(inside[2]), q=256, d=32,
                   B=92, quotient_B=E1.B, fiber=phi.J.f, G=len(phi.G),
                   Q=Q, R=r, L=L, factors=factors)


class Subfield:
    """Convert norms into the specified 128-bit polynomial basis."""

    def __init__(self, F):
        self.F = F
        assert evaluate_binary(sub.MODULUS,T128,F) == 0
        self.rows = {}
        y = 1
        for j in range(128):
            v, x = y, 1 << j
            while v:
                i = v.bit_length()-1
                if i not in self.rows:
                    self.rows[i] = v,x
                    break
                u, w = self.rows[i]
                v ^= u
                x ^= w
            y = F.mul(y,T128)
        assert len(self.rows) == 128

    def norm(self,x):
        t = y = self.F.power(x,L)
        result = 0
        while y:
            b,v = self.rows[y.bit_length()-1]
            y ^= b
            result ^= v
        assert evaluate_binary(result,T128,self.F) == t
        return result


def compile_programs(folder, reuse, portable):
    flags = ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Wpedantic"]
    if not portable:
        flags.append("-march=native")
    for name in ("transfer_d32", "pairpowers256", "paired256"):
        subprocess.run(["g++", *flags, str(HERE/(name+".cpp")), "-o", str(folder/name)], check=True)
    if not reuse:
        subprocess.run(["g++", *flags, "-fopenmp", str(HERE/"panel256.cpp"),
                        "-o", str(folder/"panel256")], check=True)


def matrix(folder,jobs):
    result = subprocess.check_output([str(folder/"transfer_d32"), "build"], cwd=folder, text=True)
    rows, cols, nonsplit, split = map(int,result.split())
    assert (rows,cols,nonsplit,split) == (8760,8361,8248,8265)
    h = sha256()
    with (folder/"transfer").open("rb") as source:
        for block in iter(lambda:source.read(1048576),b""):
            h.update(block)
    assert h.hexdigest() == HASH
    proc = subprocess.run([str(folder/"panel256"),"solve",str(rows),str(cols),
                           "transfer","basis",str(jobs)], cwd=folder, check=True,
                          capture_output=True, text=True)
    lines = (folder/"basis").read_text().splitlines()
    assert len(lines) == 1 and not (folder/"basis.p").exists()
    v = list(map(int,lines[0].split()))
    assert len(v) == cols and gcd(v[0],L) == 1
    assert all(0 <= z < L for z in v)
    assert "rank 8360" in proc.stderr+proc.stdout
    inv = pow(v[0],-1,L)
    (folder/"transfer").unlink()
    return dict(rows=rows, columns=cols, rank=cols-1, nonsplit_orbits=nonsplit,
                split_orbits=split, sha256=h.hexdigest(), vector=[(x*inv)%L for x in v])


def verify_column(folder, saved):
    col = saved["vector"]
    assert len(col) == 8361 and col[0] == 1 and all(0 <= x < L for x in col)
    (folder/"solution").write_text(" ".join(map(str,col))+"\n")
    output = subprocess.check_output([str(folder/"transfer_d32"), "verify"], cwd=folder, text=True)
    rows, tangents, traces, labels = map(int,output.split())
    assert (rows,tangents,traces,labels) == (65537,226,257,36608)
    result = subprocess.check_output([str(folder/"pairpowers256")], cwd=folder, text=True)
    count, omega, base = result.split()
    assert int(count) == labels and int(omega) == 32992
    digest = sha256((folder/"paired-labels").read_bytes()).hexdigest()
    assert digest == "110fff3085db83c86ba2f71c976ef606335092827ca9f259a72223c2bb47fcf1"
    return dict(rows=rows, tangents=tangents, traces=traces, labels=labels,
                trace_samples=int(omega),power_base=base,labels_sha256=digest)


def recover(folder,x,scalar):
    table = subprocess.check_output([str(folder/"pairpowers256"),f"{x:x}",f"{scalar:x}"],
                                    cwd=folder)
    result = subprocess.run([str(folder/"paired256")], cwd=folder, input=table,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise ArithmeticError(result.stderr.decode("utf-8",errors="replace"))
    t, received = result.stdout.split()
    assert int(received,16) == scalar and 0 <= int(t) < L
    return int(t)


def coordinates(folder, F, small, targets):
    # Only the norm calculation takes place in the 128-bit subfield.
    # The heterogeneous scales in the two tables cancel independently.
    folder128 = folder/"sub"
    embedding = Subfield(F)
    t128 = sub.recover(folder128,2,1)
    assert gcd(t128,sub.L) == 1
    baby = [sub.SmallPowers(small,p) for p in sub.SMALL]
    large, norms, sublogs, logs = [], [], [], []
    for i,x in enumerate(targets):
        v = embedding.norm(x)
        t = sub.recover(folder128,v,small.power(5,i))
        b = sub.normalize(small,v,t*pow(t128,-1,sub.L) % sub.L,baby)
        a = recover(folder,x,F.power(5,i))
        large.append(a)
        norms.append(v)
        sublogs.append(b)
        a = a*pow(large[0],-1,L) % L
        b = b*pow(sublogs[0],-1,S0) % S0
        j = a + L*((b-a)*pow(L,-1,S0) % S0)
        assert 0 <= j < N and F.power(2,j) == x
        logs.append(j)
        print(f"  0x{x:x}  log_T {j}", flush=True)
    return dict(inputs=list(map(hex,targets)), coordinates=large, subfield=list(map(hex,norms)),
                sublogs=sublogs, logs=logs, scalar_base=5)


def answers(folder,F,small,pair):
    targets = [2]
    if pair:
        targets.extend(x for x in pair if x != 2)
        targets = list(dict.fromkeys(targets))
    else:
        targets += [3, 0x84001, 1, 8, F.power(2,N-1), F.power(2,L), F.power(2,S0),
                    F.power(2,P), F.power(2,R)]
    assert len(set(targets)) == len(targets)
    report = coordinates(folder,F,small,targets)
    counts = Counter()
    factors = verify_factors(256)
    for g,a in zip(targets,report["logs"]):
        for h,b in zip(targets,report["logs"]):
            c = gcd(a,N)
            e = N//c
            assert F.power(g,e) == 1
            assert all(e % p or F.power(g,e//p) != 1 for p in factors)
            if b % c:
                assert F.power(h,e) != 1
                j = None
                counts["outside"] += 1
            else:
                j = 0 if e == 1 else b//c*pow(a//c,-1,e) % e
                assert 0 <= j < e and F.power(g,j) == h
                counts["member"] += 1
            if pair and [g,h] == pair:
                print(f"requested pair  exponent {j}  period {e}")
    return dict(report, pairs=dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",action="store_true",help="store a full standard run")
    parser.add_argument("--reuse",action="store_true",help="reuse the two saved kernel columns")
    parser.add_argument("--portable",action="store_true",help="disable native compiler flags")
    parser.add_argument("--pair",type=lambda x:int(x,0),nargs=2,metavar=("BASE","TARGET"))
    parser.add_argument("--jobs",type=int,default=4,help="number of threads for the 256-bit matrix")
    args = parser.parse_args()
    if args.save and (args.reuse or args.pair):
        parser.error("save only a full standard computation")
    if args.pair and not all(0 < z <= N for z in args.pair):
        parser.error("choose two nonzero 256-bit encodings")
    if args.jobs < 1:
        parser.error("use a positive thread count")
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    os.environ.setdefault("OPENBLAS_NUM_THREADS",str(args.jobs))
    os.environ.setdefault("OMP_NUM_THREADS",str(args.jobs))
    start = monotonic()
    F,parameters = presentation()
    small, _ = sub.presentation()
    with TemporaryDirectory(prefix="binary256-") as d:
        folder = Path(d)
        folder128 = folder/"sub"
        folder128.mkdir()
        compile_programs(folder,args.reuse,args.portable)
        sub.compile_programs(folder128,args.portable)
        if args.reuse:
            m = json.loads(RECORD.read_text())["matrix"]
            m128 = json.loads(sub.RECORD.read_text())["matrix"]
        else:
            m = matrix(folder,args.jobs)
            m128 = sub.run_matrix(folder128)
        proof = verify_column(folder,m)
        proof128 = sub.verify_column(folder128,m128)
        print(f"verified both matrices and all labels in {monotonic()-start:.2f}s",flush=True)
        report = answers(folder,F,small,args.pair)
    result = dict(parameters=parameters, matrix=m, certificate=proof,
                  certificate128=proof128, answers=report)
    raw = json.dumps(result,indent=2)+"\n"
    if args.save:
        RECORD.write_text(raw,encoding="utf-8")
    elif not args.pair:
        assert json.loads(raw) == json.loads(RECORD.read_text())
    print(report["pairs"],f"elapsed {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
