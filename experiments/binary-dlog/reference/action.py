"""Batch evaluation of the explicit single-grid circle and fiber rows.

The integer encoding of k2 makes addition XOR. For each nonzero radius,
one Walsh convolution computes the norm-circle sums at all q^2 centers.
Preparation and each application take O(q^3 log q) arithmetic operations,
including O(q^3) work for all distinct trace lines. No circle root list
or dense incidence matrix is needed.
"""

from .sections import three_points


def _walsh(a):
    """Unnormalized in-place transform over the integers, of power-of-two size."""
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for i in range(start, start+step):
                x, y = a[i], a[i+step]
                a[i], a[i+step] = x+y, x-y
        step *= 2


def _trace_line(k2, t, f):
    """Return a direction and an XOR shift for Tr(t*x) = f, with t nonzero."""
    # For t = a+b*w and x = u+v*w, the trace is b*u + (a+b)*v.
    b, a = divmod(t, k2.q)
    k = k2.base
    if b:
        return k.div(a ^ b, b), k.div(f, b)
    return None, k2.q*k.div(f, a)


class _Observations:
    """Prepare Hermitian plane equations (e, t, f), preserving input order."""

    def __init__(self, k2, forms):
        self.q = q = k2.q
        k = k2.base
        self.count = 0
        self.tangents = []
        self.lines = {}
        circles = {}
        for e, t, f in forms:
            i = self.count
            self.count += 1
            if e:
                a = k2.div(t, e)
                center = k2.bar(a)
                radius = k.div(f, e) ^ k2.norm(a)
                if radius:
                    circles.setdefault(radius, []).append((i, center))
                else:
                    self.tangents.append((i, center))
            elif t:
                line = _trace_line(k2, t, f)
                self.lines.setdefault(line, []).append(i)
            elif f:
                self.tangents.append((i, None))
            else:
                raise ArithmeticError("zero section")

        self.directions = {None: range(q)}
        for slope in range(q):
            self.directions[slope] = [q*v + k.mul(slope, v) for v in range(q)]

        norms = [k2.norm(x) for x in range(k2.order)]
        self.circles = []
        for radius, rows in circles.items():
            kernel = [int(n == radius) for n in norms]
            _walsh(kernel)
            self.circles.append((kernel, rows))

    def sums(self, finite, infinity):
        """Exact integer sums, with multiplicity q+1 at either kind of tangent."""
        out = [0]*self.count
        for i, x in self.tangents:
            out[i] = (self.q+1)*(infinity if x is None else finite[x])
        for (slope, shift), rows in self.lines.items():
            value = infinity + sum(finite[x ^ shift] for x in self.directions[slope])
            for i in rows:
                out[i] = value

        spectrum = finite.copy()
        _walsh(spectrum)
        for kernel, rows in self.circles:
            values = [x*y for x, y in zip(spectrum, kernel)]
            _walsh(values)
            # W^2 = q^2 I. Keep integer lifts until this exact division.
            for i, center in rows:
                out[i], rem = divmod(values[center], len(finite))
                if rem:
                    raise ArithmeticError("nonintegral Walsh convolution")
        return out


class Action:
    """The linear map of CircleSystem(single=True, substitute=False)."""

    def __init__(self, system):
        if not system.single or system.substitute:
            raise ValueError("need a single grid with explicit fiber variables")
        self.L, self.ncols = system.L, system.ncols
        grid, = system.grids
        k2 = system.quotient.k2
        self.infinity = next(iter(grid.p[None]))
        self.finite = [next(iter(grid.p[x])) for x in range(k2.order)]
        self.fibers = [tuple(row.items()) for row in grid.fiber_rows()]

        # Share the theta coefficients among all occurrences of each point.
        # A divisor may repeat a point, so keep all four indices.
        self.theta = list(grid.theta.values())
        index = {t: i for i, t in enumerate(grid.theta)}
        self.rhs = []

        def forms():
            for divisor in grid.divisors():
                self.rhs.append(tuple(index[t] for t in divisor))
                # The same plane as Grid.circle, before it enumerates roots.
                yield three_points(k2, divisor, grid.jets)

        self.observations = _Observations(k2, forms())

    def apply(self, col, modulus):
        """Return the row products modulo a positive divisor of L in rows() order."""
        if modulus < 1 or self.L % modulus:
            raise ValueError("modulus must be a positive divisor of L")
        if len(col) != self.ncols:
            raise ValueError("wrong input column length")
        v = [a % modulus for a in col]
        out = [sum(a*v[i] for i, a in row) % modulus for row in self.fibers]
        theta = [a*v[i] % modulus for i, a in self.theta]
        sums = self.observations.sums([v[i] for i in self.finite], v[self.infinity])
        for value, (a, b, c, d) in zip(sums, self.rhs):
            out.append((value-theta[a]-theta[b]-theta[c]-theta[d]) % modulus)
        return out
