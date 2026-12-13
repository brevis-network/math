"""Independent checks of the single-root extension algorithm.

The default uses literal scalar values, to isolate the vector reconstruction.
With --gaussian the signed-ball solver uses all its usual Fourier and lattice
steps and the short inner filter. The full integer remainder is checked in
both modes using ordinary convolution followed by monic long division.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from math import isqrt, prod

from extension_root import RootLog, threshold
from test_extension import FIELDS, field_power_table, units


def terms(boxes, k, N, W):
    for x in product(range(-W, W+1), repeat=k):
        if sum(t*t for t in x) <= N:
            for box in boxes:
                for y in product(*(range(a, b) for a, b in box)):
                    yield tuple((t+W)*j for t in x for j in y)+y


def convolve(left, right):
    c = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            c[i+j] += a*b
    return c


def remainder(bases, rule, powers):
    m = len(rule)
    value = [0]*m
    for exponents in powers:
        term = [1]
        for a, e in zip(bases, exponents, strict=True):
            for _ in range(e):
                term = convolve(term, a)
        if len(term) > len(value):
            value.extend([0]*(len(term)-len(value)))
        for j, x in enumerate(term):
            value[j] += x
    for j in range(len(value)-1, m-1, -1):
        v = value[j]
        for i, a in enumerate(rule):
            value[j-m+i] += v*a
    return tuple(value[:m])


class Literal(RootLog):
    def prime_residue(self, lift, N, W, r):
        self.stats["literal_evals"] += 1
        return sum(prod(pow(a, e, r) for a, e in zip(lift.bases(), exps, strict=True))
                   for exps in terms(self.boxes, len(lift.u), N, W)) % r


class Verify:
    def projection(self, center, k, N, h):
        s, coeff = super().projection(center, k, N, h)
        W = isqrt(N)
        data = self.data(center, k, W, h)
        expected = remainder(data.bases(), s.rule, terms(self.boxes, k, N, W))
        assert expected == coeff, (expected, coeff)
        assert sum(coeff) <= 1 << s.bits
        assert s.rule == (self.rule[0]+s.shift*self.q,)+self.rule[1:]
        assert len(set(r for r, t in s.places)) == len(s.places)
        assert prod(r for r, t in s.places) >= 1 << threshold(s.rule, s.bits)
        for r, t in s.places:
            assert (t**len(s.rule)-sum(a*t**i for i, a in enumerate(s.rule))) % r == 0
            assert all(sum(a*t**i for i, a in enumerate(b)) % r for b in data.bases())
        self.stats["coefficients"] += len(coeff)
        self.stats["full_vectors"] += 1
        return s, coeff


class RealCheck(Verify, RootLog):
    pass


class LiteralCheck(Verify, Literal):
    pass


def analyze(cls, p, rule, cases):
    stats = Counter()
    for g, h in cases:
        solver = cls(p, rule, g, h)
        answer = solver.solve()
        table = field_power_table(p, rule, g)
        assert answer == (table.index(h) if h in table else None)
        for center, k, N, target, count in solver.trace:
            W = isqrt(N)
            expected = sum(table[(center+sum(v*solver.shape.base**i
                                            for i, v in enumerate(x))) % len(table)] == target
                           for x in product(range(-W, W+1), repeat=k) if sum(t*t for t in x) <= N)
            assert expected == count
        stats["soluble"] += int(answer is not None)
        stats["cases"] += 1
        stats["checked_balls"] += len(solver.trace)
        for key, value in solver.stats.items():
            if key.startswith("max_") or key == "largest_precision":
                stats[key] = max(stats[key], value)
            else:
                stats[key] += value
    assert stats["checked_balls"] == stats["decodes"] == stats["full_vectors"] > 0
    if cls is RealCheck:
        assert stats["root_evaluations"] == stats["auxiliary_primes"]
        assert stats["theta"] and stats["short_boxes"] == stats["frequencies"]
    else:
        assert stats["root_evaluations"] == stats["literal_evals"]
    return stats


def solve_case(item):
    cls, p, rule, g, h = item
    return analyze(cls, p, rule, [(g, h)])


def audit(gaussian=False, all_units=False, workers=1):
    cls = RealCheck if gaussian else LiteralCheck
    fields = FIELDS[:3] if gaussian else FIELDS+((2, (1, 0, 1, 0, 0)), (7, (0,)))
    for p, rule in fields:
        values = units(p, rule)
        q = p**len(rule)
        if gaussian and not all_units and q > 4:
            cases = [(values[0], values[-1])]
            if q == 9:
                cases.append(((2, 0), (2, 0)))
        elif q > 9 and not all_units:
            cases = [(values[0], values[-1]), (values[-1], values[1])]
        else:
            cases = product(values, repeat=2)
        if workers == 1:
            stats = analyze(cls, p, rule, cases)
        else:
            stats = Counter()
            tasks = [(cls, p, rule, g, h) for g, h in cases]
            with ProcessPoolExecutor(workers) as pool:
                for part in pool.map(solve_case, tasks):
                    for key, value in part.items():
                        if key.startswith("max_") or key == "largest_precision":
                            stats[key] = max(stats[key], value)
                        else:
                            stats[key] += value
        if all_units:
            assert stats["cases"] == (q-1)**2
        if q == 9:
            assert stats["shifted"] > 0
        print("field", q, cls.__name__, dict(sorted(stats.items())), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--gaussian", action="store_true")
    cli.add_argument("--all", action="store_true", help="all unit pairs in each tested field")
    cli.add_argument("--workers", type=int, default=1)
    args = cli.parse_args()
    if args.workers < 1:
        cli.error("workers must be positive")
    audit(args.gaussian, args.all, args.workers)
