"""Exact small instances of the adaptive table selection in paper/adaptive.tex.

This reference keeps the spanning columns explicitly. It uses ordinary
elimination and restarts the selection on a modulus change. The asymptotic
algorithm in the paper uses additional block, caching and scheduling methods.
"""

from collections import Counter
from math import gcd

from .columns import split_kernel
from .curves import neg, sign_key
from .transfer import transfer_columns


class SecantData:
    """Materialize a grid only on its first request. Keep integer rows."""

    def __init__(self, system):
        if not system.single or system.substitute or system.quotient.d % 2:
            raise ValueError("expected one explicit grid with even shift")
        qu = system.quotient
        grid, = system.grids
        h = qu.k.order+1
        add, z = qu.E12.add, grid.b
        self.system, self.grid = system, grid
        self.pairs = system.div2[z]
        self.pos = {t: i for i, pair in enumerate(self.pairs) for t in pair}
        self.point = {x: i for i, x in enumerate(grid.p)}
        self.indices = sorted(r for r in system.twice if r and sign_key(r) == r)
        self.scalar = {sign_key(add(r, r)): i for i, r in enumerate(self.indices)}
        if len(self.scalar) != len(self.indices):
            raise ArithmeticError("doubling is not bijective on the signed labels")
        self.weights = [1]*(h*h)
        f = [0]*h
        for t in qu.Gamma:
            if system.trace[t] == z:
                i = self.pos[t]
                self.weights[i*h+self.pos[add(t, neg(qu.R))]] = h
                f[i] += pow(system.u, -qu.iota[system.diff[t]], system.L)
        self.psi = [(f[i//h]+f[i % h])*(h//w) % system.L for i, w in enumerate(self.weights)]
        self._grid = {}

    def matrix(self, label):
        if label in self._grid:
            return self._grid[label]
        qu = self.system.quotient
        h = qu.k.order+1
        r = self.indices[label]
        add = qu.E12.add
        minus = [tuple(add(t, neg(r)) for t in pair) for pair in self.pairs]
        plus = [tuple(add(t, r) for t in pair) for pair in self.pairs]
        rows = []
        for u in minus:
            for v in plus:
                _, pts = self.grid.circle(u+v)
                rows.append({self.point[x]: h for x, _ in pts})
        for t in qu.T1:
            i = self.pos[add(t, r)]
            j = self.pos[add(t, neg(r))]
            column = self.point[self.grid.labels[t]]
            for v in range(h):
                rows[i*h+v][column] -= h-1
                rows[v*h+j][column] -= h-1
        self._grid[label] = rows
        return rows

    def equations(self, label):
        # The scalar coordinate d_{2r} occupies the position of grid r.
        shift = len(self.indices)
        for row, value in zip(self.matrix(label), self.psi, strict=True):
            yield {label: -value, **{shift+i: a for i, a in row.items()}}

    def samples(self):
        qu = self.system.quotient
        out = {}
        for u in qu.T:
            if u and u[0]:
                i = self.scalar[sign_key(qu.image(u))]
                if out.setdefault(u[0], i) != i:
                    raise ArithmeticError("inconsistent sample projection")
        return dict(sorted(out.items()))


class _Split(Exception):
    """The first nonunit pivot on the current path."""


def inverse(x, m):
    g = gcd(x, m)
    if g != 1:
        if g == m:
            raise ArithmeticError("attempt to invert zero")
        raise _Split(g)
    return pow(x, -1, m)


def evaluate(row, x, m):
    return sum(a*x[i] for i, a in row.items()) % m


def clear(x, row, y, m):
    d = evaluate(row, x, m)
    if not d:
        return x
    return [(a-d*b) % m for a, b in zip(x, y, strict=True)]


def choose(cols, rows, m, batch):
    """Greedy pivot coordinates and columns of a restricted projection."""
    pivots = []
    selected = []
    for j, x in enumerate(cols):
        temp = [evaluate(r, x, m) for r in rows]
        for i, z in pivots:
            temp = [(a-temp[i]*b) % m for a, b in zip(temp, z, strict=True)]
        i = next((i for i, a in enumerate(temp) if a), None)
        if i is not None:
            scale = inverse(temp[i], m)
            pivots.append((i, [scale*a % m for a in temp]))
            selected.append(j)
            if len(pivots) == batch:
                break
    return [i for i, _ in pivots], selected


def _restrict(columns, row, modulus):
    index = next((i for i, x in enumerate(columns) if evaluate(row, x, modulus)), None)
    if index is None:
        return columns
    x = columns[index]
    scale = inverse(evaluate(row, x, modulus), modulus)
    y = [scale*a % modulus for a in x]
    return [clear(z, row, y, modulus) for i, z in enumerate(columns) if i != index]


def _select(m, cols, projection, grids, test, batch, counts):
    retained = list(range(len(projection)))

    def projected(x):
        return [evaluate(row, x, m) for row in projection]

    def check(beta):
        w = next(i for i, v in enumerate(beta) if v)
        inverse(beta[w], m)
        counts["group_tests"] += 1
        return next(((w, z) for z in range(len(beta))
                     if not test(w, z, beta[w], beta[z], m)), None)

    while True:
        active = retained[:2*batch]
        pivots, selected = choose(cols, [projection[i] for i in active], m, batch)
        if len(selected) < batch:
            kept = [active[i] for i in pivots]
            if len(active) < len(retained):
                counts["pruned"] += len(active)-len(kept)
                retained = kept+retained[len(active):]
                continue
            # The remaining coordinates determine the entire projection.
            counts["small"] += 1
            for label in dict.fromkeys([0]+kept):
                counts["final_grids"] += 1
                for row in grids(label):
                    cols = _restrict(cols, row, m)
            for x in cols:
                beta = projected(x)
                if any(beta):
                    if check(beta) is not None:
                        raise ArithmeticError("final projection failed its group check")
                    return beta
            raise ArithmeticError("empty projection")
        pairs = []
        for j in selected:
            x = cols[j]
            for row, y in pairs:
                x = clear(x, row, y, m)
            beta = projected(x)
            failure = check(beta)
            if failure is None:
                counts["early"] += 1
                return beta
            for label in dict.fromkeys([*failure, 0]):
                counts["witness_grids"] += 1
                r = next((r for r in grids(label) if evaluate(r, x, m)), None)
                if r is not None:
                    break
            else:
                raise ArithmeticError("no residual in the three witness grids")
            scale = inverse(evaluate(r, x, m), m)
            normalized = [scale*a % m for a in x]
            pairs = [(r0, clear(z, r, normalized, m)) for r0, z in pairs]
            pairs.append((r, normalized))
            counts["pivots"] += 1
        assert all(evaluate(r, z, m) == int(i == j) for i, (r, _) in enumerate(pairs)
                   for j, (_, z) in enumerate(pairs))
        # (I-UR)Z, with RU=I. The normalized columns may be used in any order.
        for row, y in pairs:
            cols = [clear(x, row, y, m) for x in cols]
        assert all(evaluate(row, z, m) == 0 for row, _ in pairs for z in cols)
        counts["batches"] += 1


def select(modulus, columns, projection, grids, test, batch, counts):
    """Select from any initial spanning family with a primitive true projection.

    Position 0 denotes the reference label in the projection and in grids().
    test(w,z,a,b,m) decides whether the two powers agree at the given modulus.
    The grid family must have the three-grid witness property in the paper.
    """
    if modulus < 2 or batch < 1 or not columns or not projection:
        raise ValueError("nontrivial modulus, family, projection and batch required")
    todo = [modulus]
    while todo:
        m = todo.pop()
        try:
            labels = _select(m, columns, projection, grids, test, batch, counts)
            yield m, labels
        except _Split as exc:
            g, = exc.args
            rest = m//gcd(m, pow(g, m.bit_length(), m))
            assert 1 < g < m and gcd(g, rest) == 1
            counts["splits"] += 1
            counts["lost_power"] += int(g*rest < m)
            if rest > 1:
                todo.append(rest)
            todo.append(g)


def adaptive_tables(data, batch, counts=None):
    """Compute relative tables, one per retained modulus. No logarithms given."""
    counts = Counter() if counts is None else counts
    qu, modulus = data.system.quotient, data.system.L
    samples = data.samples()
    zs = list(samples)
    keys = list(samples.values())
    j, scale = keys[0], 2*pow(data.system.u, -1, modulus)
    projection = [{} if k == j else {k: scale, j: -scale} for k in keys]
    field = qu.J
    denominator = field.inv(qu.alpha ^ zs[0])
    points = [field.mul(qu.alpha ^ z, denominator) for z in zs]
    cache = {}

    def test(w, z, a, b, m):
        if m not in cache:
            power, rem = divmod(field.order-1, m)
            if rem:
                raise ValueError("component does not divide the group order")
            cache[m] = [field.power(point, power) for point in points]
        return field.power(cache[m][w], b) == field.power(cache[m][z], a)

    def rows(i):
        return data.equations(keys[i])

    transfer = transfer_columns(data.grid)
    for m, basis in split_kernel(transfer, len(data.indices), lambda _x, _m: [], modulus):
        counts["initial_branches"] += 1
        for d, values in select(m, basis, projection, rows, test, batch, counts):
            yield d, dict(zip(zs, values, strict=True))
