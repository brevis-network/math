"""Fixed small-field identities used in Section 6.

Compare the logarithmic differential of the unique divisor p[R]-p[O]
with two products of lines. Test the support of the regularized net on
two complete, noncyclic finite groups. There are no external inputs.
"""
from collections import Counter

from sage.all import EllipticCurve, GF, matrix

from net_identities import ConfluentNet, fixed_curves


def differential_fixtures():
    for p, a, b in ((5, 3, 2), (7, 1, 1), (11, 0, 10), (13, 1, 2),
                    (17, 0, 5), (19, 1, 6), (23, 0, 3)):
        E = EllipticCurve(GF(p), [2, 1, 3, a, b])
        assert E.cardinality() == p
        yield E
    K = GF(25, name="g", modulus=[2, 4, 1])
    g = K.gen()
    E = EllipticCurve(K, [g, 1, 3, 2*g+2, g+3])
    assert E.cardinality() == 25
    assert (5 * E(3, g+3)).order() == 5
    yield E


def from_jet(R, p):
    """Determine the function up to a scalar in L(p[O]) by p jet conditions."""
    E = R.curve()
    K = E.base_field()
    net = ConfluentNet(E, (R,))
    A = matrix(K, list(net._rows(R, p, p)))
    ker = A.right_kernel()
    assert ker.dimension() == 1
    coeff = ker.basis()[0]
    assert not A*coeff and coeff[-1]
    # The columns of pole orders p,p-1 are x^((p-3)/2)y, x^((p-1)/2).
    # With u=x/y, these expand as u^-p (1+(p-1)a1 u/2+...) and
    # u^-(p-1) (1+...). The leading logarithmic term -p/u vanishes.
    return ((p-1)//2)*E.a1() + coeff[-2]/coeff[-1]


def line(A, B, counts):
    E = A.curve()
    K = E.base_field()
    if not A or not B:
        counts["identity"] += 1
        return K.zero()
    if A == -B:
        counts["vertical"] += 1
        return E.a1()
    x, y = A[0], A[1]
    if A == B:
        counts["tangent"] += 1
        slope = (3*x**2 + 2*E.a2()*x + E.a4() - E.a1()*y)/(2*y+E.a1()*x+E.a3())
    else:
        counts["secant"] += 1
        slope = (B[1]-y)/(B[0]-x)
    return -slope


def check_differentials(counts):
    for E in differential_fixtures():
        K = E.base_field()
        p = int(K.characteristic())
        torsion = [A for A in E.points() if not p*A]
        assert len(torsion) == p
        values = {E(0): K.zero()}
        for R in torsion:
            if not R:
                continue
            ref = from_jet(R, p)
            assert ref
            v = sum((line(j*R, R, counts) for j in range(p)), K.zero())
            assert v == ref
            A, acc = R, K.zero()
            for bit in bin(p)[3:]:
                acc = 2*acc + line(A, A, counts)
                A = 2*A
                if bit == "1":
                    acc += line(A, R, counts)
                    A += R
            assert not A and acc == ref
            # Exactly the last step is vertical in either chain.
            assert ref != acc-E.a1()
            values[R] = ref
            counts["jets"] += 1
        assert len(set(values.values())) == p
        for A, a in values.items():
            for B, b in values.items():
                assert values[A+B] == a+b
                counts["additions"] += 1
        if K.degree() == 2:
            assert any(x**p != x for x in values.values())
        counts["curves"] += 1


def check_support(counts):
    # F7 has group (Z/3)^2; F25 has group Z/9 x Z/3. Both are killed by
    # 9, so the annihilator test accepts all three cosets in either group.
    for E, P, r, independent in fixed_curves():
        if independent is None:
            continue
        K = E.base_field()
        subgroup = {i*P for i in range(r)}
        assert len(subgroup) == r and independent not in subgroup
        assert len(E.points()) == 3*r
        assert all(not r*Q for Q in E.points())
        # This fixture tests every admissible rank-two pair; Q=O,P,-P
        # are the three rank-one or direct cases in the manuscript.
        for Q in E.points():
            if Q in (E(0), P, -P):
                continue
            net = ConfluentNet(E, (P, Q))
            total = K.zero()
            for i in range(r):
                v = (i, -1)
                # A single step of length 9 in the support identity,
                # computed entirely through the confluent determinant.
                terminal = net.C(9, v)*net.W((9*i+2, -9))
                assert bool(terminal) == (i*P == Q)
                total += terminal
                counts["rank2_terms"] += 1
            assert bool(total) == (Q in subgroup)
            counts["contained" if total else "outside"] += 1
        rank_one = ConfluentNet(E, (P,))
        w = [rank_one.C(9, (i,))*rank_one.W((9*i+2,)) for i in range(10)]
        assert w[0]
        for end in (1, 2, 4, 8, 9):
            prefix = sum(w[:end+1], K.zero())
            assert bool(prefix-w[0]) == (end >= r)
            counts["prefix_differences"] += 1
            if end >= r:
                assert end < 2*r
                break


if __name__ == "__main__":
    results = Counter()
    check_differentials(results)
    check_support(results)
    assert results["outside"] == 24 and results["contained"] == 6
    assert results["curves"] == 8 and results["jets"] == 92
    print("PASS:", dict(sorted(results.items())))

