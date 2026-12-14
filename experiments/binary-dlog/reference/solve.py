"""Putting the construction together (§§3, 6 and 7).

The explicit table step at the sufficient parameters is of theoretical
interest. Use parameters(n) first to estimate its dimensions.
"""

from dataclasses import dataclass
from math import gcd

from .binary import Binary, embed_root, evaluate_binary
from .circles import CircleSystem
from .curves import Quotient, choose_curve
from .interpolate import Interpolation


@dataclass(frozen=True)
class Parameters:
    n: int
    d: int
    s: int
    q: int
    M: int
    S0: int
    L: int
    small: tuple

    @property
    def curve_order(self):
        """The next multiple of 4d strictly above q."""
        return 4*self.d*(self.q//(4*self.d)+1)

    @property
    def twist_order(self):
        return 2*(self.q+1)-self.curve_order

    @property
    def column_bound(self):
        """Single grid, before fiber substitution and sign identification."""
        return 0 if self.L == 1 else self.q**2+1+self.twist_order

    @property
    def row_bound(self):
        """Single grid, before fiber substitution and sign identification."""
        t, m = self.twist_order, self.curve_order
        return 0 if self.L == 1 else t+m*t+(t//2-1)*(self.q+1)**2

    @property
    def lean_shape(self):
        """Rows, columns of the formal single grid, including projected copies."""
        if self.L == 1:
            return 0, 0
        t, m = self.twist_order, self.curve_order
        r = t//2-1
        return t+m*t+t*(self.q+1)**2+r, self.q**2+1+t+r

    @property
    def reduced_shape(self):
        """Rows, columns after the Python substitutions at standard parameters."""
        if self.L == 1:
            return 0, 0
        t, m = self.twist_order, self.curve_order
        # The split fibers comprise (m*t+2)/2 horizontal coordinates.
        return ((t-2)//4)*(self.q+1)**2, self.q**2+1-m*t//2+t//2


def strip_primes(M, bound):
    """Return ((p,p^a),...), L with only primes above bound remaining."""
    if M < 1:
        raise ValueError("group order must be positive")
    small = []
    for p in range(2, bound+1):
        if p*p > M:
            if 1 < M <= bound:
                small.append((M, M))
                M = 1
            break
        if M % p == 0:
            power = 1
            while M % p == 0:
                M //= p
                power *= p
            small.append((p, power))
    return tuple(small), M


def parameters(n):
    if not isinstance(n, int) or n < 1:
        raise ValueError("field degree must be positive")
    d = 2*n
    s = 1 << (32*d-1).bit_length()
    q, M = s*s, (1 << n)-1
    small, L = strip_primes(M, 2*q)
    return Parameters(n, d, s, q, M, M//L, L, small)


@dataclass(frozen=True)
class Result:
    exponent: int | None
    order: int

    def check_powers(self, field, g, h):
        """Verify the returned equation or the nonmembership certificate.

        Checking the order as a power only verifies that it annihilates g.
        Its minimality follows separately from the component computations.
        """
        if self.order < 1 or field.power(g, self.order) != 1:
            return False
        if self.exponent is None:
            return field.power(h, self.order) != 1
        return 0 <= self.exponent < self.order and field.power(g, self.exponent) == h


def _small_component(field, g, h, p, power):
    cofactor = (field.order-1)//power
    G, H = field.power(g, cofactor), field.power(h, cofactor)
    e, t = 1, G
    while t != 1:
        e *= p
        if e > power:
            raise ArithmeticError("invalid prime-power projection")
        t = field.power(t, p)
    if field.power(H, e) != 1:
        return Result(None, e)
    if e == 1:
        return Result(0, 1)
    base = field.power(G, e//p)
    v, place = 0, 1
    while place < e:
        r = field.mul(H, field.power(G, -v))
        target = field.power(r, e//(p*place))
        t = 1
        for digit in range(p):
            if t == target:
                break
            t = field.mul(t, base)
        else:
            raise ArithmeticError("no Pohlig-Hellman digit")
        v += digit*place
        place *= p
    return Result(v, e)


def combine_components(field, g, h, small, L, xg, xh):
    """Combine scaled large coordinates and all known small components.

    This routine also permits an input field in a tower representation.
    """
    if not (0 < g < field.order and 0 < h < field.order):
        raise ValueError("the inputs must belong to the multiplicative group")
    r = gcd(xg, L)
    fail = xh % r != 0
    e, v = L//r, 0
    if e > 1 and not fail:
        v = (xh//r)*pow(xg//r, -1, e) % e
    for p, power in small:
        c = _small_component(field, g, h, p, power)
        if c.exponent is None:
            fail = True
        if c.order > 1 and not fail:
            v += e*((c.exponent-v)*pow(e, -1, c.order) % c.order)
        e *= c.order
    answer = Result(None if fail else v, e)
    if not answer.check_powers(field, g, h):
        raise ArithmeticError("answer fails verification")
    return answer


class LargeCoordinates:
    """A reusable table with one unknown unit shared by all inputs."""
    def __init__(self, field, interpolation, labels, L):
        self.field, self.dec, self.labels, self.L = field, interpolation, labels, L
        J = interpolation.J
        self.S0, rem = divmod(field.order-1, L)
        if L < 2 or rem or gcd(self.S0, L) != 1 or J.bits % field.bits:
            raise ValueError("incompatible orders")
        if field is J:
            self.root = None
        else:
            self.root = embed_root(field.modulus, J)
        self.step = (J.order-1)//L
        if any(z not in labels for z in interpolation.zs):
            raise ValueError("incomplete table")

    @classmethod
    def prepare(cls, field, params):
        if params.n != field.bits or params.L == 1:
            raise ValueError("invalid parameters for the table")
        k = Binary.first(params.q.bit_length()-1)
        E, Q = choose_curve(k, params.d, require_four=True, group_order=params.curve_order)
        qu = Quotient(E, Q, params.d)
        dec = Interpolation(qu.J, qu.J.inv(qu.alpha), k.sqrt(E.B), k.trace(E.A))
        labels = CircleSystem(qu, params.L, params.s % params.L, single=True).table()
        return cls(field, dec, labels, params.L)

    def coordinate(self, w):
        if not 0 < w < self.field.order:
            raise ValueError("expected a nonzero element")
        J = self.dec.J
        if self.root is not None:
            w = evaluate_binary(w, self.root, J)
        v = J.power(w, self.S0)
        R = {z: J.power(v, self.labels[z]) for z in self.dec.zs}
        answer = self.dec.recover(R)
        x, rem = divmod(answer.exponent, self.step)
        if rem:
            raise ArithmeticError("recovered exponent is off the large component")
        return x


def discrete_log(modulus, g, h):
    """Return Result(least exponent or None, order of g) in a binary field.

    Integers encode polynomials over F_2 from the constant term upwards.
    The asymptotic table construction for L>1 needs very large resources.
    """
    field = Binary(modulus)
    if not (0 < g < field.order and 0 < h < field.order):
        raise ValueError("expected two nonzero elements")
    cfg = parameters(field.bits)
    xg = xh = 0
    if cfg.L > 1:
        large = LargeCoordinates.prepare(field, cfg)
        xg = large.coordinate(g)
        xh = large.coordinate(h)
    # For n<4 the small-prime procedure also covers the whole group.
    return combine_components(field, g, h, cfg.small, cfg.L, xg, xh)

