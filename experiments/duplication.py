"""Gaussian theta sums by closest points, half shifts and duplication.

The algorithm uses exact Voronoi preprocessing to list all tied nearest
points. A separate branch-and-bound routine is kept for small independent
checks.

The basis is supplied as a tuple of independent basis vectors, allowing
an ambient dimension larger than the rank. theta_fixed returns an
integer pair with implicit denominator 2**bits and absolute error < 2**-bits.
theta_interval provides an independent, faster Acb enclosure.
"""

from dataclasses import dataclass
from functools import lru_cache
from math import factorial, isqrt, lcm

from flint import acb, arb, ctx, fmpq as Q

from dyadic import gaussian_fixed, round_ratio, rounded_shift, unit_fixed
from voronoi import all_nearest, preprocess


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def integral(a, scale):
    n, r = divmod(int(a.p)*scale, int(a.q))
    if r:
        raise ArithmeticError("grid denominator is not a multiple")
    return n


def gram_schmidt(rows):
    orth, norm, mu = [], [], []
    for row in rows:
        u = tuple(map(Q, row))
        coeff = []
        for v, w in zip(orth, norm):
            a = dot(u, v) / w
            coeff.append(a)
            u = tuple(p - a*q for p, q in zip(u, v))
        s = dot(u, u)
        if s <= 0:
            raise ValueError("singular basis")
        orth.append(u)
        norm.append(s)
        mu.append(tuple(coeff))
    return tuple(orth), tuple(norm), tuple(mu)


def nearest_points(rows, shift, gs):
    """Independent exact enumeration for small test matrices only."""
    orth, norm, mu = gs
    d = len(rows)
    alpha = tuple(dot(shift, v) / w for v, w in zip(orth, norm))
    z = [0]*d

    def center(i):
        return -alpha[i] - sum(z[j]*mu[j][i] for j in range(i+1, d))

    def point():
        return tuple(shift[j] + sum(z[i]*rows[i][j] for i in range(d))
                     for j in range(len(shift)))

    def rounded(x):
        return round_ratio(int(x.p), int(x.q))

    for i in range(d-1, -1, -1):
        z[i] = rounded(center(i))
    trial = point()
    best = dot(trial, trial)
    tied = {}
    visits = 0

    def walk(i, used):
        nonlocal best, visits
        visits += 1
        if i < 0:
            p = point()
            score = dot(p, p)
            if used != score:
                raise ArithmeticError("distance does not match the QR computation")
            if score < best:
                best = score
                tied.clear()
            if score == best:
                key = tuple(x % 2 for x in z)
                # A tie before reaching the true minimum can be temporary.
                # Two nearest points of the final minimum cannot share a key.
                tied[key] = p
            return
        c = center(i)
        m = rounded(c)
        k = 0
        while True:
            allowed = False
            for t in ((m,) if not k else (m-k, m+k)):
                value = used + norm[i]*(t-c)**2
                if value <= best:
                    allowed = True
                    z[i] = t
                    walk(i-1, value)
            if not allowed:
                break
            k += 1

    outside = dot(shift, shift) - sum(a*a*w for a, w in zip(alpha, norm))
    walk(d-1, outside)
    if not tied or len(tied) > 2**d:
        raise ArithmeticError("invalid closest-point set")
    return best, tuple(sorted(tied.values())), visits


@dataclass(frozen=True)
class State:
    delta: int           # minimum squared norm multiplied by denominator**2
    points: tuple        # all nearest points multiplied by denominator
    visits: int


@dataclass(frozen=True)
class Orbit:
    d: int
    denominator: int
    levels: tuple        # index = tag + (s != 0) * 2**d, two copies if s=0
    mass_bits: int
    # All positive squared-energy gaps are at least gap / denominator**2.
    gap: int = 1

    def schedule(self, bits):
        if bits < 1:
            raise ValueError("positive target precision required")
        v = self.d + 3*self.mass_bits + 12
        depth = 0
        while True:
            precision = bits + (depth+4)*v
            if ((1 << depth) - 1)*self.gap >= self.denominator**2 * (precision + self.mass_bits):
                return depth, precision
            depth += 1

    def edges(self):
        # The second factor always has offset zero. Addition of the two
        # half-lattice tags corresponds to bitwise xor.
        for i, state in enumerate(self.levels):
            row = []
            for b in range(1 << self.d):
                gap = self.levels[i ^ b].delta + self.levels[b].delta - state.delta
                if gap < 0:
                    raise ArithmeticError("negative normalized exponent")
                row.append((i ^ b, b, 2*gap))
            yield tuple(row)


def nearest_gap(rows, states):
    """Smallest strictly positive distance increment, in squared grid units.

    A second-nearest point admits a strictly decreasing Voronoi step.
    Its destination must be nearest, so reversing one of the signed
    table entries from a nearest point attains the second distance.
    """
    cells = preprocess(rows)
    best = None
    for state in states:
        for x in state.points:
            for v, norm in cells:
                change = norm - 2*abs(dot(x, v))
                if change < 0:
                    raise ArithmeticError("closest point outside the cell")
                if not change:
                    change = 2*norm   # one sign is tied, the other is not
                if best is None or change < best:
                    best = change
    if best is None or best <= 0:
        raise ArithmeticError("no positive gap in a positive-dimensional lattice")
    return best


def parity_mass(basis):
    """Upper bound for all normalized masses at scales at least one.

    Within each parity, z = y + 2*w with y shortest in that class.
    The midpoint inequality gives E(z) - min E >= ||F*w||**2.
    Sum the centered Gaussian in triangular coordinates. The exact
    integer ceiling of 1/sqrt(a/b) is 1 + isqrt((b-1)//a).
    """
    _, norms, _ = gram_schmidt(basis)
    bound = 1 << len(basis)
    for h in norms:
        bound *= 2 + isqrt((int(h.q) - 1)//int(h.p))
    return bound


@lru_cache(maxsize=128)
def _orbit(basis, shift, tight):
    d = len(basis)
    ambient = len(shift)
    if not d or ambient < d or any(len(row) != ambient for row in basis):
        raise ValueError("independent basis vectors and matching shift required")
    # An even multiple for all basis entries allows arbitrary half shifts.
    scale = lcm(*(2*int(x.q) for row in basis for x in row), *(int(x.q) for x in shift))
    rows = tuple(tuple(integral(x, scale) for x in row) for row in basis)
    s = tuple(integral(x, scale) for x in shift)
    states = []
    for offset in ((0,)*ambient, s):
        for a in range(1 << d):
            h = tuple(offset[j] + sum(rows[i][j]//2 for i in range(d) if (a >> i) & 1)
                      for j in range(ambient))
            states.append(State(*all_nearest(rows, h)))
    mass = 10**d * factorial(d) * (1+scale**2)**(d+1)
    if tight:
        return Orbit(d, scale, tuple(states), min(mass, parity_mass(basis)).bit_length(),
                     nearest_gap(rows, states))
    return Orbit(d, scale, tuple(states), mass.bit_length())


def orbit(basis, shift, *, tight=False):
    return _orbit(tuple(tuple(map(Q, row)) for row in basis), tuple(map(Q, shift)), tight)


def inputs(basis, shift, frequency, bits, *, tight=False):
    table = orbit(basis, shift, tight=tight)
    xi = tuple(map(Q, frequency))
    if len(xi) != len(shift):
        raise ValueError("the frequency has the wrong dimension")
    depth, precision = table.schedule(bits)
    return table, xi, depth, precision


def clipped(x, low, high):
    return min(high, max(low, x))


def theta_fixed(basis, shift, frequency, bits=64, *, tight=False):
    """Normalized duplication using integer and rational arithmetic only."""
    table, xi, depth, prec = inputs(basis, shift, frequency, bits, tight=tight)
    q = table.denominator
    scale = 1 << prec
    maximum = scale << table.mass_bits
    edges = tuple(table.edges())
    data = []
    for state in table.levels:
        re = im = 0
        for x in state.points:
            a, b = unit_fixed(dot(x, xi)/q, prec+table.d+4)
            re += a
            im += b
        data.append((len(state.points)*scale, rounded_shift(re, table.d+4),
                     rounded_shift(im, table.d+4)))

    for j in range(depth-1, -1, -1):
        next_data = []
        for row in edges:
            sq = re = im = 0
            for i, k, gap in row:
                w = clipped(gaussian_fixed(Q(gap << j, q*q), prec), 0, scale)
                if not w:
                    continue
                a, x, y = data[i]
                b, z, t = data[k]
                sq += w*a*b
                re += w*(x*z-y*t)
                im += w*(x*t+y*z)
            # Each sum above has scale 2**(3*prec). Round the positive
            # square root and the two quotient components at scale 2**prec.
            mass = clipped(isqrt(sq >> prec), scale, maximum)
            next_data.append((mass, round_ratio(re, mass << prec),
                              round_ratio(im, mass << prec)))
        data = next_data
    index = 1 << table.d
    _, x, y = data[index]
    w = clipped(gaussian_fixed(Q(table.levels[index].delta, q*q), prec), 0, scale)
    return rounded_shift(x*w, 2*prec-bits), rounded_shift(y*w, 2*prec-bits)


@lru_cache(maxsize=32768)
def _phase(x, working_bits):
    y = x - x.floor()
    return acb(2*y).exp_pi_i()


@lru_cache(maxsize=8192)
def _weight(energy, working_bits):
    if energy >= working_bits:
        # The true value is between zero and 2**(-working_bits).
        return arb(0, Q(1, 1 << working_bits))
    return (-arb.pi()*arb(energy)).exp()


def _interval(table, xi, depth, precision, working_bits):
    edges = tuple(table.edges())
    q = table.denominator
    # At t=2**depth the normalized mass outside the nearest points is
    # <= 2**mass_bits * exp(-pi*(t-1)*table.gap/q**2) < 2**(-precision).
    extra = arb(0, Q(1, 1 << precision))
    data = []
    for state in table.levels:
        value = sum((_phase(dot(p, xi)/q, working_bits)
                     for p in state.points), acb(0))
        data.append((len(state.points)+extra, value+acb(extra, extra)))
    for j in range(depth-1, -1, -1):
        next_data = []
        for row in edges:
            sq, numerator = arb(0), acb(0)
            for i, k, gap in row:
                w = _weight(Q(gap << j, q*q), working_bits)
                a, x = data[i]
                b, y = data[k]
                sq += w*a*b
                numerator += w*x*y
            if not sq > 0:
                return None
            mass = sq.sqrt()
            next_data.append((mass, numerator/mass))
        data = next_data
    index = 1 << table.d
    w = _weight(Q(table.levels[index].delta, q*q), working_bits)
    return w*data[index][1]


def theta_interval(basis, shift, frequency, bits=64, stats=None, *, tight=False):
    """Enclose the same theta by adaptive Arb/Acb interval arithmetic."""
    table, xi, depth, prec = inputs(basis, shift, frequency, bits, tight=tight)
    working_bits = max(128, bits+depth+16)
    while True:
        with ctx.workprec(working_bits):
            result = _interval(table, xi, depth, prec, working_bits)
            if result is not None and result.is_finite() and result.rad() < Q(1, 1 << bits):
                if stats is not None:
                    stats["theta"] += 1
                    stats["levels"] += depth
                    stats["orbit_cells"] += len(table.levels)
                    stats["closest_points"] += sum(len(s.points) for s in table.levels)
                    stats["largest_working_bits"] = max(stats["largest_working_bits"],
                                                       working_bits)
                return result
        working_bits *= 2
        if working_bits > 8*(prec+table.mass_bits+128):
            raise ArithmeticError("the interval recurrence failed to certify its output")
