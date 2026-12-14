"""Cross-check compressed tables and mixed radices with python3 -BS.

The grids and interpolation fixtures are below the paper's sufficient size
bounds. The quadratic fixture uses a synthetic table constructed independently
of all input pairs. Add --extended for the 21-bit tower in reference.check.
"""

import argparse
import json
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.binary import Binary, Extension, evaluate_binary
from reference.check import verify_labels
from reference.circles import CircleSystem
from reference.columns import split_kernel
from reference.compressed import CompressedCoordinates, _primitive, compressed_tables
from reference.curves import Curve, Quotient, choose_curve
from reference.interpolate import Interpolation
from reference.solve import combine_components


def compare_grids():
    """Check all three explicit one-grid examples against fiber substitution."""
    cases = {}
    for d, L in ((8, 257), (10, 11*31*41), (12, 241)):
        qu = Quotient(*choose_curve(Binary.first(4), d, require_four=True), d)
        old = CircleSystem(qu, L, 4, single=True).table()
        system = CircleSystem(qu, L, 4, substitute=False, single=True)
        moduli = []
        for D, labels in compressed_tables(system):
            assert D > 1 and L % D == 0 and gcd(prod(moduli), D) == 1
            moduli.append(D)
            assert old.keys() == labels.keys() and labels[min(labels)] == 0
            # The primitive vectors can differ by an arbitrary unit per D.
            assert gcd(D, *old.values()) == gcd(D, *labels.values()) == 1
            assert all((a*old[y]-b*old[z]) % D == 0
                       for z, a in labels.items() for y, b in labels.items())
            verify_labels(qu, D, labels, relative=True)
        assert prod(moduli) == L  # All three inputs happen to be squarefree.
        cases[d] = sorted(moduli)
    assert len(cases[10]) > 1
    return cases


def fixture():
    """Use J/k quadratic, alpha^2+alpha=32 and k=F_64, with |k*|=63.

    N(alpha+z) = z^2+z+32. Starting with the known power 2^j, solve for
    both sample indices z by the binary linear Artin-Schreier map. This
    constructs the public table before any unknown input is chosen.
    """
    k = Binary(0b1000011)
    assert k.trace(32) == 1
    J = Extension(k, [32, 1, 1])
    dec = Interpolation.experimental(J, J.inv(J.generator), 25, 1, 8, 4)
    assert len(dec.zs) == 39
    labels = {}
    for j in range(63):
        a = k.power(2, j)
        z = k.artin_schreier(a ^ 32)
        if z is not None:
            for y in (z, z ^ 1):
                assert y not in labels and J.power(J.generator ^ y, 65) == a
                labels[y] = j
    assert len(labels) == k.order

    def table(D, scale):
        assert gcd(scale, D) == 1
        ref = labels[dec.zs[0]]
        return {z: scale*(labels[z]-ref) % D for z in dec.zs}

    return k, dec, table


def check_pair(field, i, j, answer):
    """Check exact order and membership using the fixture exponents."""
    g, h = field.power(2, i), field.power(2, j)
    common = gcd(63, i)
    assert answer.order == 63//common
    assert (answer.exponent is None) == (j % common != 0)
    assert answer.check_powers(field, g, h)
    if answer.exponent is not None:
        assert (i*answer.exponent-j) % 63 == 0


def mixed_radices(k, dec, table):
    # A nonunit pivot of valuation one at 3 drops one power of 3.
    moduli = [D for D, _ in split_kernel([[21]], 0, lambda v, D: [], 63)]
    assert moduli == [21]
    coords = CompressedCoordinates(k, dec, 63, [(D, table(D, 4)) for D in moduli])
    branch, = coords.branches
    assert (branch.D, branch.B) == (21, 63)
    elements = [k.power(2, i) for i in range(63)]
    assert len(set(elements)) == 63
    xs = [coords.coordinate(w) for w in elements]
    # Digits of radices 21 and 3 must cover all possible pairs. Only the
    # first digit has the input scale. The rest depend on the norm product.
    assert {divmod(x, 21) for x in xs} == {(a, b) for a in range(3) for b in range(21)}
    for i, (w, x) in enumerate(zip(elements, xs)):
        assert x % 21 == 4*i % 21
        assert k.power(branch.G, x) == w
    members = 0
    for i, g in enumerate(elements):
        for j, h in enumerate(elements):
            ans = combine_components(k, g, h, (), 63, xs[i], xs[j])
            check_pair(k, i, j, ans)
            members += ans.exponent is not None
    return dict(radices=(21, 3), coordinates=len(xs), members=members,
                outside=len(xs)**2-members)


def branch_checks(k, dec, table):
    """Different scales on disjoint supports, embedding and small components."""
    # This irreducible is reciprocal to the fixture polynomial. Its power
    # basis needs an explicit embedding into J.
    F = Binary(0b1100001)
    assert F.modulus != k.modulus and len({F.power(2, i) for i in range(63)}) == 63
    tables = [(3, table(3, 2)), (7, table(7, 3))]
    crt = CompressedCoordinates(F, dec, 63, tables)
    assert [(b.D, b.B) for b in crt.branches] == [(3, 9), (7, 7)]
    assert crt.root is not None
    x = crt.coordinate(2)
    w = evaluate_binary(2, crt.root, dec.J)
    for b in crt.branches:
        assert k.power(w, 63//b.B) == k.power(b.G, x*(63//b.B))
    partial = CompressedCoordinates(F, dec, 9, tables[:1])
    for i, j in ((0, 0), (1, 62), (3, 1), (7, 14), (9, 2)):
        g, h = F.power(2, i), F.power(2, j)
        a = crt.solve(g, h)
        check_pair(F, i, j, a)
        assert a == partial.solve(g, h, ((7, 7),))
    return dict(crt_moduli=(9, 7), pairs=5)


def input_checks(k, dec, table):
    # Neither column generates the projection on its own. Even the
    # combined generator has no unit entry.
    v = _primitive([[15, 25], [27, 0]], [0, 1], 45)
    assert gcd(*v.values(), 45) == 1
    assert all(gcd(a, 45) != 1 for a in v.values())
    assert (5*v[0]-3*v[1]) % 45 == 0
    labels = table(21, 4)
    incomplete = labels.copy()
    del incomplete[dec.zs[-1]]
    wrong = labels.copy()
    wrong[dec.zs[-1]] += 1
    rejected = 0
    for bad in ([(21, incomplete)], [(21, wrong)], [(21, dict.fromkeys(dec.zs, 0))],
                [(3, labels)], [(3, labels), (21, labels)], [(5, labels)]):
        try:
            CompressedCoordinates(k, dec, 63, bad)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError("invalid branch data accepted")
    return dict(rejected=rejected)


def tower():
    """Discard one power of 7 from the published labels before decoding."""
    path = Path(__file__).with_name("grid_hermite_d3_input.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    k = Binary(131)
    qu = Quotient(Curve(k, 0, 13), (58, 112), 3, (1, 95))
    J, g = qu.J, qu.alpha
    assert J.f == data["cubic"]
    dec = Interpolation.experimental(J, J.inv(g), k.sqrt(13), 0, 8)
    D, L = 7*337, 7**2*337
    labels = {z: a % D for z, a in zip(data["zs"], data["labels"])}
    coords = CompressedCoordinates(J, dec, L, [(D, labels)])
    ans = coords.solve(g, g ^ 1, ((127, 127),))
    assert ans.order == J.order-1 and ans.check_powers(J, g, g ^ 1)
    assert all(J.power(g, ans.order//p) != 1 for p in (7, 127, 337))
    return dict(radices=(D, L//D), order=ans.order, exponent=ans.exponent)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true", help="add the 21-bit tower")
    args = parser.parse_args()
    print("q16", compare_grids(), flush=True)
    data = fixture()
    print("input checks", input_checks(*data), flush=True)
    print("mixed radices", mixed_radices(*data), flush=True)
    print("branches", branch_checks(*data), flush=True)
    if args.extended:
        print("tower", tower(), flush=True)
