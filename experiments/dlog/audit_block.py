"""Independent checks of the block reconstruction on small fields.

Run with python3 audit_block.py. The first check deliberately stores all
blocks and large integers to compare every coordinate and norm. The second
uses the streaming solver, regenerating the multipliers for each prime.
The third compares complete paired and prefix searches with group tables.
These checks use literal scalar values to isolate the reconstruction.
The examples in extension_block.py exercise the Fourier and lattice routines.
"""

from collections import Counter
from itertools import product
from math import prod

from audit_root import Literal, remainder, terms
from dyadic import round_ratio
from extension import at_point, eval_mod, one, times
from extension_block import BlockLog, BlockPrefixLog, blocks, parameters, recover
from test_extension import FIELDS, field_power_table, literal_scalar, units


class LiteralBlock(BlockLog):
    """Use direct scalar digit products to isolate the query algorithm."""

    prime_residue = Literal.prime_residue


def cases(fields, shifts):
    for p, rule in fields:
        v = units(p, rule)
        for shift in shifts:
            for g, h in ((v[0], v[-1]), (v[-1], v[-1])):
                solver = Literal(p, rule, g, h)
                # The ball has center 1, rank 1 and squared radius 1.
                data = solver.data(1, 1, 1, h)
                enclosing = tuple(((0, 3),)+box for box in solver.boxes)
                # Fix the shifts to exercise nonzero shifts even if b=0
                # would work. The iterator stops at the first adequate block.
                s = parameters(solver.q, rule, data, enclosing, 1 << 15, shift)
                table = field_power_table(p, rule, g)
                count = sum(table[i] == h for i in range(3))
                yield solver, data, s, count


def exact_product(a, b, rule):
    """Independent convolution and monic long division from audit_root."""
    return remainder((a, b), rule, [(1, 1)])


def check_vectors(solver, data, s, count, stats):
    p, q, m = solver.p, solver.q, len(s.rule)
    bases = data.bases()
    z = remainder(bases, s.rule, terms(solver.boxes, 1, 1, 1))
    assert min(z) >= 0 and sum(z) <= 1 << s.bits
    assert -z[0] % q == count and all(x % q == 0 for x in z[1:])
    groups = tuple(blocks(p, bases, s))
    assert len(groups) >= 2
    a = one(m)
    for group in groups:
        B, u = group.modulus, group.vector
        mass = sum(map(abs, u))
        assert B == prod(r for r, _ in group.places)
        assert sum(r.bit_length()-1 for r, _ in group.places) >= s.block_bits
        assert any(x % p for x in u)
        # LLL norm bound to the power 4m, with all comparisons integral.
        assert mass**(4*m) <= m**(2*m)*2**(m*(m-1))*B**(4*(m-1))
        assert (mass*max(1, sum(s.rule))**(2*m-2))**(2*m) <= B**(2*m-1)
        a = exact_product(a, u, s.rule)
        stats["max_block_bits"] = max(stats["max_block_bits"], B.bit_length())
        for r, t in group.places:
            assert pow(t, m, r) == eval_mod(s.rule, t, r)
            assert all(eval_mod(base, t, r) for base in bases)
            # Direct check of (Y-t)u = 0, also at multiple roots.
            assert all(x % r == 0 for x in exact_product((-t, 1), u, s.rule))
            derivative = m*pow(t, m-1, r)-sum(i*s.rule[i]*pow(t, i-1, r)
                                               for i in range(1, m))
            stats["repeated_roots"] += int(derivative % r == 0)
    points = tuple(pt for group in groups for pt in group.places)
    assert len({r for r, _ in points}) == len(points)
    assert sum(r.bit_length()-1 for r, _ in points) >= s.total_bits
    P = prod(r for r, _ in points)
    c = exact_product(a, z, s.rule)
    assert 8*sum(map(abs, c)) <= P
    j = next(i for i, x in enumerate(a) if x % p)
    scale = 8*s.cap
    fractional = acc = 0
    for r, t in points:
        ar = one(m)
        for group in groups:
            ar = times(ar, group.vector, s.rule, r)
        w = solver.prime_residue(at_point(data, t, r), 1, 1, r)
        assert all((x-w*y) % r == 0 for x, y in zip(c, ar, strict=True))
        digit = ar[j]*w*pow(P//r, -1, r) % r
        acc += digit*(P//r)
        fractional += digit*scale//r
    assert acc-round_ratio(fractional, scale)*P == c[j]
    assert -c[j]*pow(a[j], -1, q) % q == count
    stats["queries"] += 1
    stats["blocks"] += len(groups)
    stats["primes"] += len(points)
    stats["negative_coordinates"] += int(c[j] < 0)
    stats["nonconstant_coordinates"] += int(j > 0)
    stats["max_product_bits"] = max(stats["max_product_bits"], P.bit_length())


def check_stream(solver, data, s, count, stats):
    def scalar(point, r):
        return solver.prime_residue(point, 1, 1, r)

    current = Counter()
    result = recover(solver.p, solver.q, data, s, scalar, current)
    assert result == count
    assert current["root_evaluations"] == solver.stats["literal_evals"]
    assert current["lll_calls"] == (current["root_evaluations"]+1)*current["blocks"]
    # The original solver chooses its own shift and reconstructs a full
    # remainder with a single, large evaluation lattice.
    assert solver.query(1, 1, 1, solver.h) == result
    stats["queries"] += 1
    for key in ("blocks", "root_evaluations", "lll_calls", "nonconstant_coordinates"):
        stats[key] += current[key]


def check_logs(fields):
    stats = Counter()
    for p, rule in fields:
        v = units(p, rule)
        pairs = product(v, repeat=2) if len(v) <= 6 else ((v[0], v[-1]), (v[-1], v[-1]))
        for g, h in pairs:
            table = field_power_table(p, rule, g)
            expected = table.index(h) if h in table else None
            ball = LiteralBlock(p, rule, g, h)
            prefix = BlockPrefixLog(p, rule, g, h, scalar=literal_scalar)
            assert ball.solve() == prefix.solve() == expected
            stats["pairs"] += 1
            stats["soluble"] += int(expected is not None)
            stats["ball_evaluations"] += ball.stats["root_evaluations"]
            stats["prefix_evaluations"] += prefix.stats["root_evaluations"]
    print("check_logs", "fields", [p**len(rule) for p, rule in fields],
          dict(sorted(stats.items())), flush=True)


def audit():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    fields = ((7, (0,)),)+FIELDS+((2, (1, 0, 1, 0, 0)),)
    for check, selected, shifts in ((check_vectors, fields, (0, 1, 3)),
                                     (check_stream, fields[:4], (0, 1))):
        stats = Counter()
        for solver, data, s, count in cases(selected, shifts):
            check(solver, data, s, count, stats)
        assert stats["queries"] == 2*len(selected)*len(shifts)
        assert stats["nonconstant_coordinates"] > 0
        if check is check_vectors:
            assert stats["negative_coordinates"] > 0 and stats["repeated_roots"] > 0
        print(check.__name__, "fields", [p**len(rule) for p, rule in selected],
              "shifts", shifts, dict(sorted(stats.items())), flush=True)
    check_logs(fields[:4])


if __name__ == "__main__":
    audit()
