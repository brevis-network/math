"""Single-grid table construction and mixed-radix coordinate recovery.

This is a small-instance reference implementation with ordinary column
arithmetic. The sufficient parameters of the paper give very large grids.
An experimental decoder can also be supplied for finite checks.
"""

from dataclasses import dataclass
from math import gcd, prod

from .action import Action
from .binary import Binary, embed_root, evaluate_binary
from .circles import CircleSystem
from .columns import split_kernel
from .curves import O, Quotient, choose_curve
from .interpolate import Interpolation
from .kernel import bezout
from .solve import combine_components
from .transfer import transfer_columns


def _support(L, a):
    """The largest divisor of L supported on primes dividing a."""
    return gcd(L, pow(a, L.bit_length(), L))


def _weights(entries, D):
    """Sparse Bezout coefficients pairing a primitive vector to 1 mod D."""
    g, steps = D, []
    for i, a in entries.items():
        h, x, y = bezout(g, a % D)
        if h < g:
            steps.append((i, x, y))
            g = h
            if g == 1:
                break
    if g != 1:
        raise ValueError("entries do not generate the unit ideal")
    weights, t = {}, 1
    for i, x, y in reversed(steps):
        weights[i] = t*y % D
        t = t*x % D
    return weights


def _primitive(kernel, projection, D):
    """Combine projected columns, then check that they span one free line."""
    d = dict.fromkeys(projection, 0)
    remaining = D
    for col in kernel:
        # Use this column on every remaining primary component where its
        # projection is primitive. Different entries may witness different
        # primes, even when no single entry is a unit.
        missing = _support(remaining, gcd(remaining, *(col[i] for i in d)))
        part = remaining // missing
        if part > 1:
            cofactor = D // part
            e = cofactor*pow(cofactor, -1, part)
            d = {i: (a + e*col[i]) % D for i, a in d.items()}
            remaining = missing
            if remaining == 1:
                break
    weights = _weights(d, D)
    for col in kernel:
        scale = sum(a*col[i] for i, a in weights.items()) % D
        if any((col[i] - scale*v) % D for i, v in d.items()):
            raise ArithmeticError("the projected kernel is not a line")
    return d


def compressed_tables(system):
    """Yield (D, labels) for the final branches of an explicit single grid.

    Each table is relative to the smallest sample. Its common unit can
    differ from that in another branch. The D need only cover the prime
    support of system.L, so the tables should be used with lifting below.
    """
    qu = system.quotient
    if not system.single or system.substitute or qu.d % 2:
        raise ValueError("need an even shift and one grid with explicit fibers")
    samples = {}
    for U in qu.T:
        if U is O or U[0] == 0:
            continue
        i = system.dcols[qu.image(U)]
        if i not in system.projection or samples.setdefault(U[0], i) != i:
            raise ArithmeticError("inconsistent projected scalar index")
    anchor = samples[min(samples)]
    columns = transfer_columns(system.grids[0])
    action = Action(system)
    count = system.ncols - len(columns)
    for D, kernel in split_kernel(columns, count, action.apply, system.L):
        d = _primitive(kernel, system.projection, D)
        scale = 2*pow(system.u, -1, D)
        labels = {z: scale*(d[i]-d[anchor]) % D for z, i in samples.items()}
        if gcd(D, *labels.values()) != 1:
            raise ArithmeticError("sample differences are not primitive")
        yield D, labels


@dataclass(frozen=True)
class _Branch:
    D: int
    B: int
    labels: dict
    G: int
    idempotent: int


class CompressedCoordinates:
    """Reuse the same norm generators and scales for every input element.

    Supply a field F, an Interpolation over J containing F, a full component
    L of |F*| and the (D, labels) pairs from compressed_tables. The auxiliary
    field may be F itself. All products of norm values stay inside J.
    """

    def __init__(self, field, interpolation, L, tables):
        self.field, self.dec, self.L = field, interpolation, L
        J = interpolation.J
        self.M, self.N = M, N = field.order-1, J.order-1
        if L <= 1 or M % L or gcd(L, M//L) != 1 or N % M:
            raise ValueError("incompatible orders")
        self.root = None
        if field is not J and field is not J.base:
            self.root = embed_root(field.modulus, J)
        zs = interpolation.zs
        if not zs:
            raise ValueError("empty sample set")
        z0 = zs[0]
        inv = J.inv(interpolation.factors[z0])
        ratios = {z: J.mul(f, inv) for z, f in interpolation.factors.items()}
        branches = []
        covered = 1
        for D, raw in tables:
            if D <= 1 or L % D or gcd(covered, D) != 1:
                raise ValueError("expected pairwise coprime divisors of L above 1")
            B = _support(L, D)
            covered *= B
            if any(z not in raw for z in zs):
                raise ValueError("incomplete table")
            labels = {z: (raw[z]-raw[z0]) % D for z in zs}
            # Take the norm once, after forming the Bezout product in J.
            product = 1
            for z, a in _weights(labels, D).items():
                product = J.mul(product, J.power(ratios[z], a))
            G = J.power(product, N//M)
            base = J.power(G, M//D)
            if any(J.power(base, a) != J.power(ratios[z], N//D)
                   for z, a in labels.items()):
                raise ValueError("table is inconsistent with its norm generator")
            e = (L//B)*pow(L//B, -1, B)
            branches.append(_Branch(D, B, labels, G, e))
        if covered != L:
            raise ValueError("incomplete prime support")
        self.branches = tuple(branches)

    @classmethod
    def prepare(cls, field, params):
        """Construct the entire table at the sufficient parameters for L > 1."""
        if params.n != field.bits or params.L <= 1:
            raise ValueError("invalid parameters for the table")
        k = Binary.first(params.q.bit_length()-1)
        E,Q = choose_curve(k, params.d, require_four=True, group_order=params.curve_order)
        qu = Quotient(E, Q, params.d)
        system = CircleSystem(qu, params.L, params.s, substitute=False, single=True)
        dec = Interpolation(qu.J, qu.J.inv(qu.alpha), k.sqrt(qu.E.B), k.trace(qu.E.A))
        return cls(field, dec, params.L, compressed_tables(system))

    def _lift(self, w, branch):
        """Return x mod B with w/G^x a B-th power in the embedded field."""
        J = self.dec.J
        x, r = 0, 1
        while r < branch.B:
            # The residual is an r-th power. Its projected value has order
            # dividing E, even if E and r share primes.
            E = gcd(branch.B//r, branch.D)
            residual = J.mul(w, J.power(branch.G, -x))
            v = J.power(residual, self.M//(r*E))
            R = {z: J.power(v, a % E) for z, a in branch.labels.items()}
            exponent = self.dec.recover(R).exponent
            digit, rem = divmod(exponent, self.N//E)
            if rem or not 0 <= digit < E:
                raise ArithmeticError("recovered exponent is off the digit component")
            x += r*digit
            r *= E
        if J.power(w, self.M//r) != J.power(branch.G, x*(self.M//r)):
            raise ArithmeticError("lifted coordinate fails the power check")
        return x

    def coordinate(self, w):
        """Recover one coordinate modulo L by lifting each branch and using CRT."""
        if not 0 < w < self.field.order:
            raise ValueError("expected a nonzero element")
        if self.root is not None:
            w = evaluate_binary(w, self.root, self.dec.J)
        return sum(b.idempotent*self._lift(w, b) for b in self.branches) % self.L

    def solve(self, g, h, small=()):
        """Combine the lifted coordinates with the known small prime powers."""
        small = tuple(small)
        if prod(power for _, power in small)*self.L != self.M:
            raise ValueError("small prime powers must cover the complementary factor")
        return combine_components(self.field, g, h, small, self.L,
                                  self.coordinate(g), self.coordinate(h))
