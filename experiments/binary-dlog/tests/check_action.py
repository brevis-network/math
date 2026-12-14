"""Check batch circle evaluation against literal planes and sparse rows.

These small q and d are experimental, below the sufficient size bounds.
Run `python3 -BS tests/check_action.py` from the project root.
"""

from collections import Counter
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.action import Action, _Observations
from reference.binary import Binary, Quadratic
from reference.circles import CircleSystem
from reference.curves import Quotient, choose_curve


def all_planes(bits):
    """Check every coefficient of every nonzero form, including all scalings."""
    k = Binary.first(bits)
    k2 = Quadratic(k)
    q, size = k.order, k2.order
    # Separate the multiplicities into disjoint binary digits. No digit can
    # exceed q+1, even for the tangent with all roots at infinity.
    width = (q+1).bit_length()
    finite = [1 << (width*x) for x in range(size)]
    infinity = 1 << (width*size)
    forms, expected = [], []
    types = Counter()
    for e in range(q):
        leading = [k.mul(e, k2.norm(x)) for x in range(size)]
        for t in range(size):
            # Literal substitution at all finite x. Bucket by the unique f
            # making e*N(x) + t*x + (t*x)^q + f zero.
            buckets = [[] for _ in range(q)]
            for x in range(size):
                tx = k2.mul(t, x)
                f = leading[x] ^ tx ^ k2.bar(tx)
                buckets[f].append(finite[x])
            for f, roots in enumerate(buckets):
                if not (e or t or f):
                    continue
                if not e:
                    roots.append(infinity)
                assert len(roots) in (1, q+1)
                if len(roots) == 1:
                    types["finite tangent" if e else "infinite tangent"] += 1
                    expected.append((q+1)*roots[0])
                else:
                    types["norm" if e else "trace"] += 1
                    expected.append(sum(roots))
                forms.append((e, t, f))
    assert len(forms) == q**4-1
    assert types == {"finite tangent": size*(q-1), "infinite tangent": q-1,
                     "norm": size*(q-1)**2, "trace": q*(size-1)}
    obs = _Observations(k2, iter(forms))
    assert len(obs.circles) == q-1 and len(obs.lines) == q*(q+1)
    assert obs.sums(finite, infinity) == expected
    return len(forms)


def grid_test(bits, d, L, u, moduli):
    k = Binary.first(bits)
    qu = Quotient(*choose_curve(k, d, require_four=True), d)
    system = CircleSystem(qu, L, u, single=True, substitute=False)
    grid, = system.grids
    rows = list(system.rows())
    rng = Random(173*d + L)
    n = system.ncols
    checks = 0
    with patch("reference.circles.roots", side_effect=AssertionError("enumerated roots")):
        action = Action(system)
        assert len(action.fibers) == len(grid.fibers)
        assert len(rows) == len(grid.fibers) + len(action.rhs)
        assert action.observations.lines and action.observations.tangents
        assert any(len(set(divisor)) < 4 for divisor in action.rhs)

        # Every basis vector tests one entire matrix column, including the
        # signs of scalar terms and the column at infinity, in rows() order.
        basis = [0]*n
        for j in range(n):
            basis[j] = 1
            assert action.apply(basis, L) == [row.get(j, 0) for row in rows]
            assert basis[j] == 1
            basis[j] = 0
            checks += 1

        for m in moduli:
            for _ in range(4):
                col = [rng.randrange(-L*L, L*L) for _ in range(n)]
                original = col.copy()
                expected = [sum(c*col[j] for j, c in row.items()) % m for row in rows]
                assert action.apply(col, m) == expected
                assert col == original
                checks += 1

        for bad, m in ((basis[:-1], L), (basis+[1], L), (basis, 0),
                       (basis, -1), (basis, 2), (basis, L+1)):
            try:
                action.apply(bad, m)
            except ValueError:
                continue
            raise AssertionError("invalid input accepted")
    return dict(q=k.order, d=d, L=L, rows=len(rows), columns=n, checks=checks)


def tests():
    planes = sum(all_planes(bits) for bits in (1, 2, 3))
    grids = [
        grid_test(4, 10, 11*31*41, 4, (11*31*41, 31*41, 11, 1)),
        # This modulus contains a prime square and q+1. Tangent coefficients
        # vanish on the factor 17; the scalar side still needs evaluation.
        grid_test(4, 12, 9*5*17, 4, (9*5*17, 9*5, 9, 3, 17)),
    ]
    return dict(planes=planes, grids=grids)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(tests())
