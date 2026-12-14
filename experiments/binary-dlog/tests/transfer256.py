"""Finite, certified calculations over F_(2^40), F_(2^56), F_(2^64).

Every surface matrix uses small-field data alone. After solving, verify
the complete linear-factor table directly in the requested binary field.
Use --reuse for just the verification and the common-power decoders.
"""

import argparse
from collections import Counter
from itertools import product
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
from reference.filtered import Filtered
from reference.interpolate import omega
from reference.solve import Result, combine_components, strip_primes

# n -> |E(k)|, B, Q, R*, retained prime components. These explicit
# factors are used only in the reduced finite tests of this file.
CASES = {
    40: (240, 2, (89, 152), (33, 100), (61681,)),
    56: (252, 34, (20, 234), (33, 123), (15790321,)),
    64: (240, 2, (84, 233), (32, 44), (641, 65537, 6700417)),
}


def embed(k, F):
    w = embed_root(k.modulus, F)
    return [evaluate_binary(a, w, F) for a in range(k.order)]


def crt(residues, moduli):
    x, D = 0, 1
    for a, m in zip(residues, moduli, strict=True):
        x += D*((a-x)*pow(D, -1, m) % m)
        D *= m
    return x


class Case:
    def __init__(self, n):
        self.start = monotonic()
        self.n, self.d = n, n//8
        self.m, B, Q, R, self.factors = CASES[n]
        self.F, self.k = F, k = Binary.first(n), Binary(0x11b)
        self.small, self.L = strip_primes(F.order-1, 512)
        assert prod(self.factors) == self.L
        for p in self.factors:
            assert p > 512 and not any(p % a == 0 for a in range(2, isqrt(p)+1))
        self.qu = qu = Quotient(Curve(k, 0, B), Q, self.d, R)
        assert qu.E1.A == 0 and qu.E1.exact_order(R, self.m) and len(qu.G) == self.m
        assert self.m % (2*self.d) == 0
        self.to_big = e = embed(k, F)
        self.to_k2 = e2 = embed(k, Binary(65581))
        self.from_k2 = {v: c for c, v in enumerate(e2)}
        self.from_k2[65536] = None
        self.alpha = Polynomials(F).root_of_split([e[a] for a in qu.J.f])
        self.zs = [e[a] for a in omega(k, k.sqrt(B), 0)]
        self.info = dict(n=n, modulus=F.modulus, q=256, d=self.d, m=self.m, B=B,
                         Q=Q, R=R, quotient_B=qu.E1.B, increment=qu.verify_orbit(),
                         horizontal=qu.J.f, t=e[2], t2=e2[2], alpha=self.alpha,
                         labels=len(self.zs)+1, small=self.small, retained=self.factors)

    def args(self, p):
        R = self.qu.R
        u = 16 if self.d % 2 == 0 else p-16
        assert pow(u, self.m, p) == pow(256, self.d, p) == 1
        return [str(a) for a in (self.m, self.d, self.to_k2[self.qu.E1.B],
                                 self.to_k2[R[0]], self.to_k2[R[1]], p, u, 512)]

    def matrix(self, exe, directory, p):
        import numpy as np
        from modular_panel import PrimePanel

        def stage(name):
            return subprocess.check_output([str(exe), name, *self.args(p)],
                                           cwd=directory, text=True).splitlines()
        dims, raw = stage("build")
        rows, width, nonsplit, split = map(int, dims.split())
        index = [self.from_k2[int(x)] for x in raw.split()]
        assert len(set(index)) == len(index) == width-nonsplit and index[0] is None
        matrix = np.fromfile(directory/"transfer", dtype=np.uint32).reshape(rows, width)
        V, summary = PrimePanel(p).kernel(matrix)
        assert V.shape == (width, 1) and summary["rank"] == width-1
        v = V[:, 0]
        # Normalize only after finding the entire kernel.
        fixed = next(i for i in range(len(index)) if v[i])
        v = v*pow(int(v[fixed]), -1, p) % p
        (directory/"solution").write_text(" ".join(map(str, v))+"\n")
        count, tangents, traces = map(int, stage("verify")[0].split())
        assert count == 65537 and tangents == len(self.qu.T1) and traces == 257
        print(f"{self.n} bits, mod {p}, rank {width-1}/{width}, "
              f"{count} rows verified in {monotonic()-self.start:.2f}s", flush=True)
        return dict(prime=p, u=int(self.args(p)[-2]), split=split, nonsplit=nonsplit,
                    tangent_rows=tangents, trace_rows=traces, checked=count,
                    minor=summary, fixed=fixed, index=index, delta=list(map(int, v[:len(index)])))

    def table(self, p, data):
        """Turn the scalar coordinates into logarithms and prove their scale."""
        assert data["prime"] == p and data["u"] == int(self.args(p)[-2])
        delta = dict(zip(data["index"], data["delta"], strict=True))
        qu, F, u = self.qu, self.F, data["u"]
        assert len(qu.T) % 4 == 2
        odd = {qu.E2.add(U, U) for U in qu.T}
        labels = {}
        for U in qu.T:
            if U is None:
                continue
            V = qu.image(U)
            b = delta[None if V is None else V[0]]
            if self.d % 2 == 0 and U not in odd:
                b *= pow(u, -self.d, p)
            value = 2*pow(u, -1, p)*(b-delta[None]) % p
            z = self.to_big[U[0]]
            assert labels.setdefault(z, value) == value
        assert sorted(labels) == sorted([0]+self.zs)

        # An independent certificate of correctness in F. The prime order
        # and nontriviality of one projected ratio fix the common scale.
        first = self.zs[0]
        second = next(z for z in self.zs if labels[z] != labels[first])
        ratio = F.div(self.alpha ^ second, self.alpha ^ first)
        E = (F.order-1)//p
        base = F.power(ratio, E*pow(labels[second]-labels[first], -1, p))
        assert base != 1 and F.power(base, p) == 1
        assert all(F.power(self.alpha ^ z, E) == F.power(base, b) for z, b in labels.items())
        return labels, dict(first=first, second=second, base=base)

    def samples(self, tables):
        out = {}
        for data in tables:
            p = data["prime"]
            labels, check = self.table(p, data)
            data["certificate"] = check
            out[p] = {z: labels[z] for z in self.zs}
        assert tuple(out) == self.factors
        return out

    def decoder(self, p):
        if self.n == 40:
            return Filtered(self.F, 16, self.d, self.alpha, self.zs, p)
        if self.n == 56:
            from decoder56 import Decoder
        else:
            from decoder64 import Decoder
        return Decoder(self.F, self.alpha, self.zs, p)

    def check_answers(self, tables):
        F, M = self.F, self.F.order-1
        divisors = [p for p, _ in self.small] + list(self.factors)
        # This choice supplies a useful test base. It does not enter
        # the table construction or the decoders.
        g = next(z for z in range(2, F.order) if all(F.power(z, M//p) != 1 for p in divisors))
        targets = list(dict.fromkeys([g, 2, 3, 0x84001, 0x123456789, 0x51ABCDEF3,
                                      0x10BDB023CD, 1, F.power(g, M-1), F.power(g, self.L),
                                      F.power(g, M//self.L), F.power(g, M//3)]
                                     + [F.power(g, p) for p in self.factors]))
        coords, dims = [], []
        for p in self.factors:
            E, dec = M//p, self.decoder(p)
            vals, ranks = [], []
            for i, w in enumerate(targets):
                a = F.power(w, E)
                scalar = F.power(3, i+1)
                row = {z: F.mul(scalar, F.power(a, b)) for z, b in tables[p].items()}
                rec = dec.recover(row)
                x = rec["coordinate"]
                assert 0 <= x < p and rec["scalar"] == scalar
                assert all(F.mul(scalar, F.power(self.alpha ^ z, E*x)) == v for z, v in row.items())
                ranks.append(rec["kernel_dim"])
                vals.append(x)
            coords.append(vals)
            dims.append(ranks)
            print(f"{self.n} bits, mod {p}, {len(targets)} coordinates verified, "
                  f"{monotonic()-self.start:.2f}s", flush=True)
        xw = [crt(v, self.factors) for v in zip(*coords)]
        assert gcd(xw[0], self.L) == 1
        answers = [[combine_components(F, a, b, self.small, self.L, x, y)
                    for b, y in zip(targets, xw)] for a, x in zip(targets, xw)]
        logs = [v.exponent for v in answers[0]]
        assert all(F.power(g, l) == w for w, l in zip(targets, logs))
        assert all(l*xw[0] % self.L == t for l, t in zip(logs, xw))
        counts = Counter()
        for i, j in product(range(len(logs)), repeat=2):
            a, b = logs[i], logs[j]
            r = gcd(M, a)
            e = M//r
            want = None if b % r else (0 if e == 1 else (b//r)*pow(a//r, -1, e) % e)
            assert answers[i][j] == Result(want, e)
            counts["member" if want is not None else "outside"] += 1
        print("base", g, "logs", logs, "pairs", dict(counts), flush=True)
        return dict(base=g, targets=targets, coordinates=coords, kernel_dims=dims, logs=logs,
                    pairs=dict(counts), multiplier_base=3)



def run(n, args):
    case = Case(n)
    path = HERE/f"transfer{n}.json"
    if args.reuse:
        report = json.loads(path.read_text(encoding="utf-8"))
        tables = report["tables"]
    else:
        with TemporaryDirectory(prefix="small-transfer-") as tmp:
            directory = Path(tmp)
            exe = directory/"small"
            subprocess.run(["g++", "-std=c++17", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
                            "-O3", str(HERE/"transfer256.cpp"), "-o", str(exe)], check=True)
            tables = [case.matrix(exe, directory, p) for p in case.factors]
    samples = case.samples(tables)
    if n == 40:
        same = json.loads((HERE/"binary40_single.json").read_text())["grid"]
        assert tables[0]["index"] == same["t1_x"] and tables[0]["delta"] == same["delta"]
        labels = dict(same["labels"])
        assert all(labels[z] == samples[61681][case.to_big[z]] for z in labels if z)
    print("power certificates verified", n, list(samples), flush=True)
    result = dict(parameters=case.info, tables=tables)
    if not args.tables_only:
        result["answers"] = case.check_answers(samples)
    data = json.dumps(result, indent=2)+"\n"
    if args.save:
        path.write_text(data, encoding="utf-8")
    else:
        stored = json.loads(path.read_text(encoding="utf-8"))
        assert json.loads(data) == {k: stored[k] for k in result}
    print("finished", n, f"{monotonic()-case.start:.2f}s", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, choices=sorted(CASES), help="run this degree only")
    parser.add_argument("--reuse", action="store_true", help="read the saved scalar coordinates")
    parser.add_argument("--tables-only", action="store_true", help="skip common-power decoding")
    parser.add_argument("--save", action="store_true", help="regenerate the evidence files")
    args = parser.parse_args()
    if args.save and (args.reuse or args.tables_only):
        parser.error("regenerate only with the complete computation")
    os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
    os.environ.setdefault("OMP_NUM_THREADS", "4")
    for n in ([args.n] if args.n else CASES):
        run(n, args)


if __name__ == "__main__":
    main()

