"""Check the two successive folded extractions of the small-space kernel solve.

The test forms integer moments by one block at a time, solves the resulting
Toeplitz system, reconstructs only selected entries of each product by CRT
and compares with an independent dense oracle on small matrices. It uses
simple integer arithmetic. No running-time claim is tested here.

Run python3 -BS -Werror tests/check_projector.py.
"""

from collections import Counter
from math import gcd, prod
from random import Random

from check_blocks import Nonunit, columns, flatten, rank, solve, times
from check_condense import check_order, make_evaluation, ratio, reconstruct, size
from check_detshort import add, eye, mul, tr, zero
from check_diagonal import reduce_mod
from check_merges import inv
from check_panels import forward, right


def chunks(total, step):
    for start in range(0, total, step):
        yield list(range(start, min(total, start+step)))


def moments(a, e, t):
    """Keep one block B^j E and emit only its indicated rows."""
    block, result = e, []
    for _ in range(2*t-1):
        block = mul(a, block)
        result.append(mul(tr(e), block))
    return result


def auxiliary(a, e, t, data, q):
    """Use the same integer representatives in every auxiliary modulus."""
    d, v, first = data
    mat = []
    for i in range(t):
        row = [first[i]]
        for j in range(1, t):
            item = mul(d[i], v[j])
            if i:
                item = add(item, mat[i-1][j-1])
            row.append(reduce_mod(item, q))
        mat.append(row)
    chain = forward(a, e, right(a, e, flatten(mat), t, q), t, q)
    p = reduce_mod(add(eye(len(a)), chain, -1), q)
    return p, times(a, p, q)


class Reader:
    """Row numbers first select folded evaluations, then original coordinates."""

    def __init__(self, a, e, t, data, m, h, stats):
        n = len(a)
        self.m, self.n, self.h, self.stats = m, n, h, stats
        self.a, self.e, self.t, self.data = a, e, t, data
        self.width, self.windows = 2*h, (4*n+h-1)//h
        self.rows = self.width*self.windows
        self.theta = ratio(12*n, m)
        check_order(self.theta, 12*n, m)
        self.apply = make_evaluation(self.theta, n, self.rows, m)
        base = max(1, n*size(a))
        self.bound = base*(1+n*n*base**(2*t)*(m+2*n*m*m))*(n*m**3)**2

    def read(self, requests):
        """Each request is a choice P or S, row list and column list."""
        def sample(q):
            pair = auxiliary(self.a, self.e, self.t, self.data, q)
            full = []
            for source in pair:
                left = self.apply(source, q)+source
                full.append(tr(self.apply(tr(left), q)+tr(left)))
            return [full[kind][i][j] for kind, ii, jj in requests for i in ii for j in jj]

        values = iter(reconstruct(sample, self.bound, self.stats))
        pieces = [[[next(values) % self.m for _ in jj] for _ in ii] for _, ii, jj in requests]
        assert next(values, None) is None
        self.stats["requested entries"] += sum(len(ii)*len(jj) for _, ii, jj in requests)
        return pieces

    def blocks(self, ranges, first):
        """Read S, or P minus the correction determined by the first extraction."""
        if first is None:
            return self.read([(1, ii, jj) for ii, jj in ranges])
        aa, bb, mid = first
        plan = [(0, ii, jj) for ii, jj in ranges]
        if not aa:
            return self.read(plan)
        plan += [(0, ii, bb) for ii, _ in ranges]
        plan += [(1, aa, jj) for _, jj in ranges]
        parts = self.read(plan)
        count = len(ranges)
        return [reduce_mod(add(v, times(times(x, mid, self.m), y, self.m), -1), self.m)
                for v, x, y in zip(parts[:count], parts[count:2*count], parts[2*count:], strict=True)]

    def choose(self, first, group):
        """Select rows and columns jointly and keep only the small inverse."""
        aa, bb, mid = [], [], []
        for step in range(self.h.bit_length()+1):
            best = 0
            for positions in chunks(self.windows, group):
                batch = [list(range(j*self.width, (j+1)*self.width)) for j in positions]
                plan = [(idx, idx) for idx in batch]
                if aa:
                    plan += [(idx, bb) for idx in batch]+[(aa, idx) for idx in batch]
                data = self.blocks(plan, first)
                count = len(batch)
                for j, idx in enumerate(batch):
                    item = data[j]
                    if aa:
                        cross = times(times(data[count+j], mid, self.m), data[2*count+j], self.m)
                        item = reduce_mod(add(item, cross, -1), self.m)
                    ii, jj, _ = columns(item, range(self.width), self.m)
                    self.stats["windows"] += 1
                    if len(ii) > best:
                        best = len(ii)
                        picked = [idx[i] for i in ii], [idx[j] for j in jj]
                self.stats["groups"] += 1
            if not best:
                if step > 1:
                    self.stats["multistep"] += 1
                return aa, bb, mid
            aa += picked[0]
            bb += picked[1]
            assert len(aa) == len(set(aa)) == len(bb) == len(set(bb)) <= self.h
            mid = inv(self.blocks([(aa, bb)], first)[0], self.m)
        raise ArithmeticError("too many updates")

    def generate(self, group):
        first = self.choose(None, group)
        second = self.choose(first, group)
        bb = second[1]
        basis = []
        if bb:
            for ii in chunks(self.n, max(1, self.n//3)):
                basis += self.blocks([([self.rows+i for i in ii], bb)], first)[0]
        return first, second, basis

def verify(a, e, t, m, primes, stats, group):
    n, data = len(a), []
    mm = moments(a, e, t)
    w, g, h = solve([reduce_mod(x, m) for x in mm], m, primes, data)
    assert 0 <= h <= n
    # Direct multiplication is used for the independent reference path.
    k, y, v, u = [], [], e, tr(e)
    for _ in range(t):
        k.insert(0, v)
        v = mul(a, v)
        u = mul(u, a)
        y += u
    k = flatten([k])
    assert times(y, k, m) == w
    p = reduce_mod(add(eye(n), mul(mul(k, g), y), -1), m)
    s = times(a, p, m)
    assert auxiliary(a, e, t, data, m) == (p, s)
    if h == 0:
        assert p == zero(n, n) and all(rank(a, prime) == n for prime in primes)
        stats["empty"] += 1
        return
    reader = Reader(a, e, t, data, m, h, stats)
    first, second, basis = reader.generate(group)
    v = [[pow(reader.theta, i*j, m) for j in range(n)] for i in range(reader.rows)]

    def certify(mat, selection):
        left, right, mid = selection
        if not left:
            assert mat == zero(n, n)
            return [], []
        x = times(mat, tr([v[i] for i in right]), m)
        y = times(mid, times([v[i] for i in left], mat, m), m)
        assert times(x, y, m) == mat
        assert times(times(mid, [v[i] for i in left], m), x, m) == eye(len(left))
        return x, y

    _, y = certify(s, first)
    r = p
    if y:
        x = times(p, tr([v[i] for i in first[1]]), m)
        r = reduce_mod(add(p, mul(x, y), -1), m)
    assert times(a, r, m) == zero(n, n) and times(r, r, m) == r
    assert certify(r, second)[0] == basis
    assert len(first[0])+len(second[0]) <= h
    for prime in primes:
        assert len(second[0]) == n-rank(a, prime)
        assert len(first[0]) == rank(s, prime)
        assert len(second[0]) == rank(r, prime)
    # Compare the returned image with the independent kernel generator list.
    _, _, ker = columns(a, range(n), m)
    assert len(ker) == len(second[0])
    if ker:
        assert times(a, basis, m) == zero(n, len(ker))
        ref = tr(list(ker.values()))
        assert times(r, ref, m) == ref
        aug = [b+c for b, c in zip(basis, ref, strict=True)]
        assert len(columns(aug, range(2*len(ker)), m)[0]) == len(ker)
    stats["nonzero first"] += bool(first[0])
    stats["nonzero second"] += bool(second[0])
    stats["both nonzero"] += bool(first[0]) and bool(second[0])
    stats["verified"] += 1
    stats["composite"] += m not in primes
    stats["prime power"] += any(m % (p*p) == 0 for p in primes)


def trial(a, t, m, primes, stats, group):
    todo, done = [m], []
    while todo:
        d = todo.pop()
        try:
            verify(a, tr(eye(len(a))[::t]), t, d, [p for p in primes if d % p == 0], stats, group)
            done.append(d)
        except Nonunit as exc:
            modulus, x = exc.args
            assert modulus == d
            part = gcd(d, x)
            other = d//gcd(d, pow(part, d.bit_length(), d))
            assert 1 < part < d
            todo += [part]+([other] if other > 1 else [])
            stats["splits"] += 1
            stats["precision drops"] += part*other != d
    assert all(sum(d % p == 0 for d in done) == 1 for p in primes)
    assert m % prod(done) == 0
    stats["inputs"] += 1


def main():
    rng, stats = Random(73612), Counter()
    for t, b in ((2, 1), (3, 1), (2, 2), (3, 2), (4, 2)):
        n = t*b
        perm = [row[1:]+row[:1] for row in eye(n)]
        for m, primes in ((131, [131]), (193**2, [193]), (131*193, [131, 193])):
            for case in range(6):
                target = eye(n)
                if case == 0:
                    target = perm
                if case >= 2:
                    for j in range(1+(case % (n-1))):
                        target[n-1-j][n-1-j] = 0
                if case == 3:
                    target[0][0] = primes[0]
                if case >= 4:
                    target = mul([[rng.randrange(-9, 10) for _ in range(n-1)] for _ in range(n)],
                                 [[rng.randrange(-9, 10) for _ in range(n)] for _ in range(n-1)])
                # Independently prescribe residue modulo the odd m and parity.
                a = [[z+m*((z-p) % 2) for z, p in zip(row, wanted, strict=True)]
                     for row, wanted in zip(target, perm, strict=True)]
                assert reduce_mod(a, 2) == perm
                trial(a, t, m, primes, stats, 2+(case % 3))
    assert all(stats[name] for name in ("empty", "both nonzero", "composite", "prime power",
                                       "splits", "precision drops", "verified"))
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
