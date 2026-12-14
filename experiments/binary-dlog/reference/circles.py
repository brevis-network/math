"""The homogeneous circle matrix of §4, with optional fiber substitution.

Only E, Q, R*, L, u and small-field operations occur here. No target-field
logarithm or multiplicative generator is supplied to the system.
"""

from itertools import product, combinations_with_replacement
from math import gcd

from .curves import O, neg, point_key, sign_key, sigma
from .kernel import Kernel
from .sections import (pencil_jet, pencil_value, plane, projective_value,
                       roots, segre_jet, segre_value, three_points)


def accumulate(row, data, scalar):
    for i, a in data.items():
        row[i] = row.get(i, 0)+a*scalar


def reduced(row, m):
    return {i: t for i, a in row.items() if (t := a % m)}


class Grid:
    """One of the two representatives b in T1/2*T1."""
    def __init__(self, system, b):
        self.system = sys = system
        qu = sys.quotient
        self.b = b
        self.omega = omega = next(t for t in qu.Gamma if sys.trace[t] == b)
        c = sys.diff[omega]
        add, k2 = qu.E12.add, qu.k2
        base = add(c, neg(qu.R))
        self.theta = {}
        jets1 = {}
        self.base = base
        self.labels = {}
        for t in qu.Gamma:
            a = add(b, neg(sys.trace[t]))
            self.theta[t] = sys.dcols[a], pow(sys.u, -qu.iota[sys.diff[t]], sys.L)
            W = add(t, neg(omega))
            if sys.single:
                v = pencil_value(qu.E12, W, base)
                jets1[t] = v
                self.labels[t] = None if v[1] == 0 else k2.div(*v)
            else:
                jet = pencil_jet(qu.E12, W, base)
                jets1[t] = jet
                self.labels[t] = projective_value(k2, jet)
        make = segre_value if sys.single else segre_jet
        self.jets = {t: make(k2, jets1[t], jets1[add(t, qu.R)]) for t in qu.Gamma}
        self.fibers = {}
        total = add(b, qu.R)
        for t in qu.Gamma:
            other = add(total, neg(t))
            x = self.labels[t]
            if self.labels[other] != x:
                raise ArithmeticError("wrong pencil involution")
            rhs = self.rhs((t, other))
            if self.fibers.setdefault(x, rhs) != rhs:
                raise ArithmeticError("inconsistent row for a fiber")
        self.p = {}
        for x in [None, *range(k2.order)]:
            if sys.substitute and x in self.fibers:
                self.p[x] = self.fibers[x]
            else:
                self.p[x] = {sys.ncols: 1}
                sys.ncols += 1
        self._check_boundary()

    def _check_boundary(self):
        sys, z = self.system, self.labels
        qu = sys.quotient
        k2 = qu.k2
        add = qu.E12.add
        if len({z[t] for t in qu.T1}) != len(qu.T1):
            raise ArithmeticError("repeated rational label")
        for t in qu.T1:
            a = add(self.b, neg(add(t, t)))
            coeff = (1 + pow(qu.k.order, -1, sys.L)) % sys.L
            if self.fibers[z[t]] != reduced({sys.dcols[a]: coeff}, sys.L):
                raise ArithmeticError("boundary value is incorrect")
            x = None if z[t] is None else k2.bar(z[t])
            if x != z[add(self.b, neg(t))]:
                raise ArithmeticError("wrong conjugation on a pencil label")

    def rhs(self, points):
        row = {}
        for t in points:
            i, a = self.theta[t]
            row[i] = row.get(i, 0) + a
        return reduced(row, self.system.L)

    def fiber_rows(self):
        if not self.system.substitute:
            for x, rhs in self.fibers.items():
                row = self.p[x].copy()
                accumulate(row, rhs, -1)
                yield reduced(row, self.system.L)

    def divisors(self, skip_symmetric=True):
        """C_- + C_+ with repetition. Remove duplications by swapping halves."""
        sys = self.system
        add = sys.quotient.E12.add
        for a in sys.representatives if skip_symmetric else sys.quotient.T1:
            if sys.single and (a is O or a not in sys.twice):
                continue
            minus = sys.div2[add(self.b, neg(a))]
            plus = sys.div2[add(self.b, a)]
            if skip_symmetric and minus is plus:
                pairs = combinations_with_replacement(minus, 2)
            else:
                pairs = product(minus, plus)
            for C, D in pairs:
                yield C+D

    def circle(self, divisor):
        k2 = self.system.quotient.k2
        cut = three_points if self.system.single else plane
        form = cut(k2, divisor, self.jets)
        return form, tuple(roots(k2, form))

    def circle_row(self, divisor):
        _, pts = self.circle(divisor)
        row = {}
        for x, mult in pts:
            accumulate(row, self.p[x], mult)
        accumulate(row, self.rhs(divisor), -1)
        return reduced(row, self.system.L)


class CircleSystem:
    """Rational divisors, unknown labels and streamed sparse equations."""

    def __init__(self, quotient, L, u, *, substitute=True, single=False):
        self.single = single
        self.quotient = qu = quotient
        self.L, self.u, self.substitute = L, u, substitute
        if (L <= 1 or gcd(u, L) != 1 or (u*u-qu.k.order) % L
                or pow(u, qu.d, L) != 1):
            raise ValueError("need L>1, u^2=q and u^d=1 modulo L")
        k2, add = qu.k2, qu.E12.add
        self.conj = {t: sigma(t, k2) for t in qu.Gamma}
        self.trace = {t: add(t, self.conj[t]) for t in qu.Gamma}
        self.diff = {t: add(t, neg(self.conj[t])) for t in qu.Gamma}
        self.representatives = tuple(t for t in qu.T1 if t == sign_key(t))
        idx = {a: i for i, a in enumerate(self.representatives)}
        self.dcols = {a: idx[sign_key(a)] for a in qu.T1}
        self.ncols = len(idx)
        self.div2 = {a: [] for a in qu.T1}
        for U, V in combinations_with_replacement(qu.T1, 2):
            self.div2[add(U, V)].append((U, V))
        for U, V in self.conj.items():
            if point_key(U) < point_key(V):
                self.div2[self.trace[U]].append((U, V))
        if any(len(v) != qu.k.order+1 for v in self.div2.values()):
            raise ArithmeticError("wrong rational divisor count")
        self.twice = {add(t, t) for t in qu.T1}
        if single:
            if len(qu.G) % 4 or len(qu.T1) % 4 != 2:
                raise ValueError("the single grid requires 4 dividing the curve order")
            Z = next(t for t in qu.T1 if t is not O and t[0] == 0)
            assert Z not in self.twice
            self.grids = (Grid(self, Z),)
            self.projection = [idx[a] for a in self.representatives
                               if a in self.twice and a is not O]
        else:
            outside = next(t for t in qu.T1 if t not in self.twice)
            self.grids = (Grid(self, O), Grid(self, outside))
            self.projection = list(range(len(self.representatives)))

    def rows(self, skip_symmetric=True):
        for grid in self.grids:
            yield from grid.fiber_rows()
        for grid in self.grids:
            for divisor in grid.divisors(skip_symmetric):
                yield grid.circle_row(divisor)

    def kernel(self, skip_symmetric=True):
        B = Kernel(self.ncols, self.L)
        for row in self.rows(skip_symmetric):
            B.push(row)
        return B

    def project(self, B):
        """A primitive d-vector and the labels b indexed by x(U)."""
        qu, m = self.quotient, self.L
        v = B.primitive(self.projection)
        d = {a: v.get(i, 0) for a, i in self.dcols.items()}
        scale = 2*pow(self.u, -1, m)
        labels = {}
        anchor = O
        if self.single:
            if qu.d % 2:
                raise ValueError("the projection-to-samples argument uses an even shift")
            U0 = next(U for U in qu.T if U is not O and U[0] != 0)
            anchor = qu.image(U0)
        for U in qu.T:
            if U is O or (self.single and U[0] == 0):
                continue
            V = qu.image(U)
            if self.single and (V not in self.twice or V is O):
                raise ArithmeticError("an image is outside the projected subgroup")
            b = scale*(d[V]-d[anchor]) % m
            if labels.setdefault(U[0], b) != b:
                raise ArithmeticError("opposite lifts gave different values")
        return d, labels

    def table(self):
        return self.project(self.kernel())[1]

