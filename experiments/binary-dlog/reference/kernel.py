"""Deterministic exact solvers over binary fields and Z/modulus.

These routines prioritize readability over complexity constants. A column
basis is selected in the given order when solving an affine field system.
The modular kernel uses a sparse version of the column operations of §6.
"""

from math import gcd


def echelon(field, rows, nvars):
    """A pivot dictionary for augmented rows, with the pivot set to one."""
    pivots = {}
    mul, inv = field.mul, field.inv
    for data in rows:
        v = list(data)
        if len(v) != nvars+1:
            raise ValueError("invalid augmented row length")
        for i in range(nvars):
            a = v[i]
            if a:
                p = pivots.get(i)
                if p is None:
                    z = inv(a)
                    pivots[i] = [0]*i + [mul(z, x) for x in v[i:]]
                    break
                for j in range(i, nvars+1):
                    v[j] ^= mul(a, p[j])
        else:
            if v[-1]:
                raise ValueError("inconsistent field equations")
    return pivots


def back_substitute(field, pivots, nvars, free=None):
    result = [0]*nvars
    if free is not None:
        if free in pivots:
            raise ValueError("requested free variable is a pivot")
        result[free] = 1
    for i in sorted(pivots, reverse=True):
        row = pivots[i]
        y = row[-1]
        for j in range(i+1, nvars):
            y ^= field.mul(row[j], result[j])
        result[i] = y
    return result


def solve(field, rows, nvars):
    """Return the solution with all nonpivotal coordinates zero."""
    return back_substitute(field, echelon(field, rows, nvars), nvars)


def kernel_line(field, rows, nvars):
    """A nonzero kernel vector in the nullity-one case."""
    aug = (list(row) + [0] for row in rows)
    p = echelon(field, aug, nvars)
    if len(p) != nvars-1:
        raise ArithmeticError("expected a one-dimensional nullspace")
    free = next(i for i in range(nvars) if i not in p)
    return back_substitute(field, p, nvars, free)


def bezout(a, b):
    """Return g, x, y with gcd(a,b)=g=ax+by, for a, b positive."""
    g, h, x, u, y, v = a, b, 1, 0, 0, 1
    while h:
        q, r = divmod(g, h)
        g, h, x, u, y, v = h, r, u, x-q*u, v, y-q*v
    return g, x, y


def combine(v, x, w, y, modulus):
    """Return x*v+y*w. Vectors have sparse integer coordinates."""
    if x == 1:
        z = v.copy()
    elif x:
        z = {i: t for i, a in v.items() if (t := a*x % modulus)}
    else:
        z = {}
    if y:
        for i, a in w.items():
            t = (z.get(i, 0)+a*y) % modulus
            if t:
                z[i] = t
            else:
                z.pop(i, None)
    return z


class Kernel:
    """The image of B equals the solution module of all rows seen so far.

    Store nonzero columns of B and the transposed incidence lists. Retain
    redundant generators if needed. No primality test or factorization.
    """

    def __init__(self, count, modulus):
        if count < 0 or modulus < 2:
            raise ValueError("invalid module")
        self.modulus = modulus
        self.count = count
        self.columns = {i: {i: 1} for i in range(count)}
        self.rows = [{i: 1} for i in range(count)]
        self.seen = self.changed = 0
        self.unit_pivots = self.pair_steps = self.scalings = 0

    def _replace(self, key, col):
        for i in self.columns.pop(key, ()):
            del self.rows[i][key]
        if col:
            self.columns[key] = col
            for i, x in col.items():
                self.rows[i][key] = x

    def product(self, row):
        w = {}
        for i, a in row.items():
            if not 0 <= i < self.count:
                raise IndexError(i)
            for j, v in self.rows[i].items():
                w[j] = w.get(j, 0)+a*v
        return {j: t for j, a in w.items() if (t := a % self.modulus)}

    def push(self, row):
        """Intersect the current image with the kernel of a sparse row.

        Return the index by which the size of the module has dropped.
        """
        self.seen += 1
        w = self.product(row)
        if not w:
            return 1
        self.changed += 1
        B, m = self.columns, self.modulus

        # Shortcut for a unit pivot. Subtract its multiple in each other
        # column and drop it, since its new parameter is constrained to 0.
        units = (j for j, a in w.items() if gcd(a, m) == 1)
        j = min(units, key=lambda i: (len(B[i]), i), default=None)
        if j is not None:
            self.unit_pivots += 1
            inv = pow(w.pop(j), -1, m)
            v = B[j]
            for i, a in w.items():
                self._replace(i, combine(B[i], 1, v, -inv*a % m, m))
            self._replace(j, {})
            return m

        # General Bezout step. The pivot may become the zero column after
        # scaling. A nonzero active coordinate always has a nonzero column.
        j = min(w)
        r = w.pop(j)
        for i, a in w.items():
            g, x, y = bezout(r, a)
            v, z = B[j], B[i]
            self._replace(j, combine(v, x, z, y, m))
            self._replace(i, combine(v, -a//g, z, r//g, m))
            r = g
            self.pair_steps += 1
        k = m // gcd(r, m)
        self._replace(j, combine(B[j], k, {}, 0, m))
        self.scalings += 1
        return k

    def primitive(self, projection):
        """Select a column combination primitive on the named coordinates.

        If the projected image is a free cyclic summand, this is a generator.
        Return a full solution so that the unused coordinates can be checked.
        """
        m = L = self.modulus
        out = {}
        for i in projection:
            for j, a in self.rows[i].items():
                remaining = gcd(m, pow(a, L.bit_length(), m))
                factor = m // remaining
                if factor > 1:
                    cofactor = L // factor
                    idempotent = cofactor*pow(cofactor, -1, factor)
                    out = combine(out, 1, self.columns[j], idempotent, L)
                    m = remaining
                    if m == 1:
                        return out
        raise ValueError("no primitive projection")

    def check(self, row):
        if self.product(row):
            raise ArithmeticError("a kernel generator fails an equation")

