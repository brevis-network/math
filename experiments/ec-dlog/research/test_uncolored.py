"""Tests of carry exclusion and arbitrary multiple-answer behavior. No input."""
from collections import Counter
from itertools import combinations
from math import prod


def parameters(bases):
    D, A = [], 1
    for b in bases:
        D.append(A)
        A *= b
    d = len(bases)
    H = d*(2*d+9)+1
    assert min(bases) >= (d+2)*(H+1)
    offsets = [(d+2)*l*sum(D) for l in range(H)]
    assert offsets[-1] < A
    return D, A, offsets


def good_shifts(bases, r, x, st):
    d = len(bases)
    D, A, shifts = parameters(bases)
    assert 0 <= x <= 4*A and 2*A < r
    bad = set()
    for k in range(-4, 2*d+5):
        for u, b in zip(D, bases):
            excludes = [s for s in shifts if (x+k*r+s)//u % b < d]
            assert len(excludes) <= 1
            bad.update(excludes)
            st['conditions'] += 1
            st['negative'] += (x+k*r < 0)
    good = set(shifts)-bad
    assert good
    for s in good:
        tau, W = divmod(x+s, A)
        digits = [(W//u) % b for u, b in zip(D, bases)]
        assert 0 <= tau <= 4 and min(digits) >= d
        assert sum(u*t for u, t in zip(D, digits)) == W
        st['good'] += 1
    st['bad'] += len(bad)
    st['cases'] += 1
    return good


def decode(indices, ask, d):
    if not ask(set()):
        return []
    active = [indices]
    while any(len(y) > 1 for y in active):
        next_parts = []
        for y in active:
            if len(y) <= 1:
                next_parts.append(y)
                continue
            mid = len(y)//2
            for part in (y[:mid], y[mid:]):
                if not ask(set(part)):
                    next_parts.append(part)
        if len(next_parts) > d:
            return []
        active = next_parts
    return sorted(part[0] for part in active if part)


def table_test(bases, r, xs, st):
    # Equality in a cyclic group is compared directly modulo r.
    D, A, shifts = parameters(bases)
    d = len(bases)
    labels = sorted(b*u for B, u in zip(bases, D) for b in range(1, B))
    assert len(set(labels)) == len(labels) and 2*max(labels) < r
    residues = {}
    for sub in combinations(labels, d):
        residues.setdefault(sum(sub) % r, []).append(sub)
    st['subsets'] += sum(map(len, residues.values()))
    for x in xs:
        period = x == r
        assert (period or x < r) and x <= 4*A
        good = good_shifts(bases, r, x, st)
        answers = set()
        for s in shifts:
            for tau in range(5):
                hit = residues.get((x+s-tau*A) % r, [])
                st['queries'] += 1
                st['wrap'] += any(sum(U) != x+s-tau*A for U in hit)
                st['multiple'] += len(hit) > 1
                if s in good:
                    assert len(hit) <= 1
                    if hit:
                        sub, = hit
                        for u, b in zip(D, bases):
                            assert sum(1 for a in sub if a % u == 0 and 1 <= a//u < b) == 1
                def ask(removed):
                    candidates = [sub for sub in hit if removed.isdisjoint(sub)]
                    if len(candidates) > 1:
                        # An arbitrary, deliberately inconsistent answer is allowed.
                        return (len(removed)+tau+sum(removed)) % 3 != 0
                    return bool(candidates)
                sel = decode(labels, ask, d)
                if s in good and hit:
                    assert tuple(sel) == hit[0]
                if len(sel) != d or tuple(sel) not in hit:
                    continue
                y = sum(sel)-s+tau*A
                valid = (1 <= y <= 4*A) if period else (0 <= y < r)
                if valid and (y-x) % r == 0:
                    answers.add(y)
        assert answers == {x}
        st['reads'] += 1
        st['period'] += period
    st['tables'] += 1


def main():
    # Numerical illustration in the manuscript, independently checked by pairs.
    labels = list(range(1,128))+[128*i for i in range(1,128)]
    hits = lambda x:[(u,v) for u,v in combinations(labels,2) if (u+v-x)%32769==0]
    assert len(hits(8192)) == 31
    assert hits(8192+1032)==[(8, 72*128)]
    assert all((8192+1032+k*32769)%16384==72*128+8+k for k in range(-4,9))
    st = Counter()
    for d in (1, 2, 3, 4, 7, 11, 19):
        H = d*(2*d+9)+1
        low = (d+2)*(H+1)
        for B in ([low+i for i in range(d)],
                  [2**(low.bit_length()+(i % 2)) for i in range(d)]):
            A = prod(B)
            for r in (2*A+1, 3*A-2, 4*A, 7*A+31):
                for x in (0, 1, 2, A-1, A, 3*A, 4*A-1, 4*A, r % (4*A+1)):
                    good_shifts(B, r, x, st)
    for bases in ([40], [112, 117], [128, 128], [128, 256]):
        A = prod(bases)
        for r in (2*A+1, 3*A-2, 4*A):
            xs = (0, 1, bases[0], A-1, A, 2*A-1, r-1, r)
            table_test(bases, r, xs, st)
    assert min(st['bad'], st['multiple'], st['period'], st['wrap']) > 0
    print('Schedules={cases}, digit and wrap constraints={conditions}, negative representatives={negative}.'.format(**st))
    print('Good offsets={good}, excluded offsets={bad}.'.format(**st))
    print('Enumerated tables={tables}, distinct subsets per table summed={subsets}, queries={queries}, wrapped={wrap}, multiple={multiple}.'.format(**st))
    print('Exact recoveries={reads}, including first positive periods={period}.'.format(**st))
    print('PASS')


if __name__ == '__main__':
    main()
