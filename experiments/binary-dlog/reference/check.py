"""Reproducible exact checks. Run from the project root with python -m reference.check."""

import argparse
from collections import Counter
from itertools import product
import json
from math import gcd, prod
from pathlib import Path
from random import Random

from .binary import Binary, Quadratic, Extension, embed_root, evaluate_binary
from .circles import CircleSystem
from .curves import Curve, Quotient, choose_curve
from .interpolate import Interpolation
from .kernel import Kernel
from .solve import (LargeCoordinates, Result, combine_components, discrete_log,
                    parameters, strip_primes)


def kernel_tests():
    rng = Random(274128)
    cases = units = pairs = scales = 0
    for m in (4, 6, 8, 9, 10, 12, 15, 21):
        for n in (1, 2, 3):
            for _ in range(6):
                B = Kernel(n, m)
                valid = set(product(range(m), repeat=n))
                for _ in range(4):
                    a = {i: rng.randrange(m) for i in range(n)}
                    before = len(valid)
                    index = B.push(a)
                    valid = {v for v in valid if sum(v[i]*x for i, x in a.items()) % m == 0}
                    assert index*len(valid) == before
                    image = {(0,)*n}
                    for c in B.columns.values():
                        image = {tuple((x+t*c.get(i, 0)) % m for i, x in enumerate(v))
                                 for v in image for t in range(m)}
                    assert image == valid
                    primitive = any(gcd(*v, m) == 1 for v in image)
                    try:
                        b = B.primitive(range(n))
                    except ValueError:
                        assert not primitive
                    else:
                        v = tuple(b.get(i, 0) for i in range(n))
                        assert primitive and v in image and gcd(*v, m) == 1
                    cases += 1
                units += B.unit_pivots
                pairs += B.pair_steps
                scales += B.scalings
    assert min(units, pairs, scales)
    return dict(prefixes=cases, unit_steps=units, bezout_pairs=pairs, scalings=scales)


def field_tests():
    for bits in range(1, 9):
        k = Binary.first(bits)
        k2 = Quadratic(k)
        for i in range(k.order):
            x = k.artin_schreier(i)
            assert (x is None) == bool(k.trace(i))
            if x is not None:
                assert k.square(x) ^ x == i
            y = k2.artin_schreier(i)
            assert k2.square(y) ^ y == i
            if i:
                assert k.mul(i, k.inv(i)) == k2.mul(y, k2.inv(y)) == 1
        assert k2.square(k2.w) == k2.w ^ k2.trace_one
        assert k2.bar(k2.w) == k2.power(k2.w, k.order)
    k = Binary.first(5)
    qu = Quotient(*choose_curve(k, 3), 3)
    J = qu.J
    f = Binary.first(15)
    root = embed_root(f.modulus, J)
    assert evaluate_binary(f.modulus, root, J) == 0
    rng = Random(57215)
    for _ in range(48):
        x, y = rng.randrange(f.order), rng.randrange(f.order)
        u = evaluate_binary(x, root, J)
        v = evaluate_binary(y, root, J)
        assert u ^ v == evaluate_binary(x ^ y, root, J)
        assert J.mul(u, v) == evaluate_binary(f.mul(x, y), root, J)
    return dict(binary_degrees=list(range(1, 9)), embedding_degree=f.bits, pairs=48)


def small_tests():
    counts = Counter()
    for n in range(1, 7):
        F = Binary.first(n)
        for g in range(1, F.order):
            logs = {}
            t = 1
            while t not in logs:
                logs[t] = len(logs)
                t = F.mul(g, t)
            assert t == 1
            for h in range(1, F.order):
                answer = discrete_log(F.modulus, g, h)
                assert answer == Result(logs.get(h), len(logs))
                counts["member" if h in logs else "outside"] += 1
    for M in range(1, 300):
        for bound in (1, 2, 3, 4, 7, 17, 40):
            small, L = strip_primes(M, bound)
            assert M == L*prod(z for p, z in small)
            assert all(L % i for i in range(2, bound+1))
            for p, power in small:
                assert p <= bound and all(p % i for i in range(2, p))
                assert power % p == 0
                while power % p == 0:
                    power //= p
                assert power == 1
    assert parameters(31).L == 2**31-1
    return dict(counts)


def verify_labels(qu, L, labels, *, relative=False):
    """Check all labels at once, including the exact order of their common base.

    Only used on small test cases. The prime divisors of L are not supplied
    to the kernel routine.
    """
    J = qu.J
    assert gcd(*labels.values(), L) == 1
    inv = J.inv(qu.alpha ^ min(labels)) if relative else 1
    powers = {z: J.power(J.mul(z ^ qu.alpha, inv), (J.order-1)//L) for z in labels}
    # Find a combination of the labels with value one.
    from .kernel import bezout
    r, base = L, 1
    for z, a in labels.items():
        if a:
            r, x, y = bezout(r, a)
            base = J.mul(J.power(base, x), J.power(powers[z], y))
    assert r == 1 and J.power(base, L) == 1
    assert all(J.power(base, a) == powers[z] for z, a in labels.items())
    factors, rem = strip_primes(L, L)
    assert rem == 1 and all(J.power(base, L//p) != 1 for p, _ in factors)
    return base


def circle_test(bits, d, L, u, explicit=False, single=False):
    k = Binary.first(bits)
    qu = Quotient(*choose_curve(k, d, require_four=single), d)
    delta = qu.verify_orbit()
    sys = CircleSystem(qu, L, u, substitute=not explicit, single=single)
    B = sys.kernel()
    _, table = sys.project(B)
    base = verify_labels(qu, L, table, relative=single)
    primitive = B.primitive(sys.projection)
    # In small systems one can certify cyclicity directly on the projection.
    cols = sys.projection
    if single:
        from .curves import neg
        from .sections import pencil_jet, plane, segre_jet, roots
        g, = sys.grids
        add = qu.E12.add
        jets = {t: pencil_jet(qu.E12, add(t, neg(g.omega)), g.base) for t in qu.Gamma}
        jj = {t: segre_jet(qu.k2, jets[t], jets[add(t, qu.R)]) for t in qu.Gamma}
        for C in g.divisors(skip_symmetric=False):
            # The normalizations of the two plane vectors need not agree.
            # All ordered pairs, including repeated intersections, are checked.
            old = plane(qu.k2, C, jj)
            assert dict(roots(qu.k2, old)) == dict(g.circle(C)[1])
        assert min(table) != 0 and table[min(table)] == 0
    for c in B.columns.values():
        for i in cols:
            for j in cols:
                assert (primitive.get(i, 0)*c.get(j, 0) -
                        primitive.get(j, 0)*c.get(i, 0)) % L == 0
    return dict(q=k.order, d=d, L=L, u=u % L, explicit_fibers=explicit, single=single,
                A=qu.E.A, B=qu.E.B, Q=qu.Q, R=qu.R, shift=delta, fiber=qu.J.f,
                columns=sys.ncols, rows=B.seen, changes=B.changed,
                columns_left=len(B.columns), bezout_pairs=B.pair_steps,
                labels=table, check_base=base)


def section_tests():
    """One small case with literal enumeration of P^1 for every circle."""
    qu = Quotient(*choose_curve(Binary.first(3), 10), 10)
    sys = CircleSystem(qu, 31*151, 512)
    k2, q = qu.k2, qu.k.order
    high = Counter()
    types = Counter()
    B = sys.kernel()
    for grid in sys.grids:
        for C in grid.divisors(skip_symmetric=False):
            high[max(Counter(C).values())] += 1
            (e, t, f), pts = grid.circle(C)
            types[("norm" if e else "trace") if len(pts) > 1 else "point"] += 1
            assert sum(mult for x, mult in pts) == q+1
            actual = set()
            if not e:
                actual.add(None)
            for x in range(k2.order):
                tx = k2.mul(t, x)
                if k2.mul(k2.norm(x), e) ^ tx ^ k2.bar(tx) ^ f == 0:
                    actual.add(x)
            assert {x for x, mult in pts} == actual
            B.check(grid.circle_row(C))
    assert set(high) == {1, 2, 3, 4}
    return dict(max_multiplicity=dict(high), circle_types=dict(types))


def tower_test():
    """The 21-bit example. Read only the published grid labels and targets."""
    path = Path(__file__).resolve().parents[1]/"tests"/"grid_hermite_d3_input.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    k = Binary(131)
    qu = Quotient(Curve(k, 0, 13), (58, 112), 3, (1, 95))
    assert qu.J.f == data["cubic"] and qu.E1.B == 109
    assert qu.verify_orbit() == (58, 112)
    J, g, L = qu.J, qu.alpha, 16513
    labels = dict(zip(data["zs"], data["labels"]))
    labels[0] = data["label0"]
    verify_labels(qu, L, labels)
    dec = Interpolation.experimental(J, J.inv(g), k.sqrt(13), 0, 8)
    large = LargeCoordinates(J, dec, labels, L)
    targets = data["targets"]
    xs = [large.coordinate(w) for w in targets]
    assert gcd(xs[0], L) == 1
    counts = Counter()
    logs = []
    for i, v in enumerate(targets):
        for j, w in enumerate(targets):
            ans = combine_components(J, v, w, ((127, 127),), L, xs[i], xs[j])
            counts["member" if ans.exponent is not None else "outside"] += 1
            if i == 0:
                assert ans.order == J.order-1
                logs.append(ans.exponent)
            # Verify exact order and least representative separately.
            for p in (7, 127, 337):
                if ans.order % p == 0:
                    assert J.power(v, ans.order//p) != 1
    assert counts == Counter(member=213, outside=43)
    assert logs[targets.index(g ^ 1)] == 542354
    assert logs[targets.index(J.power(g, 19) ^ J.power(g, 14) ^ 1)] == 1270940
    return dict(targets=targets, coordinates=xs, logs=logs, pairs=dict(counts))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true",
                        help="add a larger grid and the 21-bit interpolation example")
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run without -O so that all checks are active")
    results = {}
    def run(name, f, *a):
        results[name] = f(*a)
        print(name, results[name], flush=True)
    run("fields", field_tests)
    run("kernel", kernel_tests)
    run("small", small_tests)
    run("sections", section_tests)
    run("q8", circle_test, 3, 10, 31*151, 512)
    run("q8_explicit", circle_test, 3, 10, 31*151, 512, True)
    run("q16", circle_test, 4, 12, 241, 4)
    run("q16_bezout", circle_test, 4, 3, 91, 16**2)
    run("odd_d8", circle_test, 4, 8, 257, 4, False, True)
    run("odd_d10", circle_test, 4, 10, 11*31*41, 4, False, True)
    run("odd_d12", circle_test, 4, 12, 241, 4, False, True)
    if args.extended:
        run("q32", circle_test, 5, 3, 7*151, 32**2)
        run("tower", tower_test)
    if args.save:
        args.save.write_text(json.dumps(results, indent=2, sort_keys=True)+"\n",
                             encoding="utf-8")


if __name__ == "__main__":
    main()

