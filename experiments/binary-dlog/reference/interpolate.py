"""Two interpolations on a trace-selected subset of a binary field (§2)."""

from dataclasses import dataclass
from math import isqrt

from .binary import Polynomials, trim
from .kernel import solve


def omega(k, c, eta):
    if not 0 < c < k.order or eta not in (0, 1):
        raise ValueError("invalid trace parameters")
    return [z for z in range(1, k.order) if eta ^ k.trace(z ^ k.div(c, z))]


def consecutive(k, a, z, count):
    for _ in range(count):
        yield a
        a = k.mul(a, z)


@dataclass(frozen=True)
class Round:
    """Multiplicities, and degrees of the two nonzero polynomials."""
    nu: tuple
    mu: tuple
    deg_D: int
    deg_A: int


@dataclass(frozen=True)
class Recovery:
    exponent: int
    multiplier: int
    shift: int
    first: Round
    second: Round


class Interpolation:
    """Recover x from lambda*(1+beta*z)^x for z in Omega.

    With the default options we require the sufficient hypotheses of §2.
    The separate class method 'experimental' supports finite checks below
    that bound, including the asymmetric split in the 21-bit example.
    """

    def __init__(self, J, beta, c, eta, *, _experiment=None):
        self.J, self.k, self.d = J, J.base, J.degree
        self.q, self.N = self.k.order, J.order-1
        if not (0 < beta < J.order and self.d >= 2):
            raise ValueError("invalid beta or degree")
        self.beta = beta
        if _experiment is None:
            self.low = self.high = s = isqrt(self.q)
            if s*s != self.q or s < 32*self.d:
                raise ValueError("theorem requires q=s^2 and s>=32*d")
            self.high_center = self.low_center = s//2
        else:
            self.low, self.low_center, self.high_center = _experiment
            self.high, rem = divmod(self.q, self.low)
            if rem or min(self.low, self.high) < 2:
                raise ValueError("invalid asymmetric split")
        orbit = [beta]
        for _ in range(1, self.d):
            orbit.append(J.power(orbit[-1], self.q))
        if len(set(orbit)) != self.d or J.power(orbit[-1], self.q) != beta:
            raise ValueError("beta does not have a full Frobenius orbit")
        self.f = [[1, x] for x in orbit]
        self.g = [[1, J.power(x, self.low)] for x in orbit]
        self.zs = omega(self.k, c, eta)
        self.factors = {z: 1 ^ J.mul(beta, z) for z in self.zs}
        self.deg_A = self.d*self.low
        self.deg_D = self.d*self.high

    @classmethod
    def experimental(cls, J, beta, c, eta, low, low_center=0, high_center=None):
        if high_center is None:
            high_center = (J.base.order//low)//2
        return cls(J, beta, c, eta, _experiment=(low, low_center, high_center))

    def _rows(self, R):
        for z in self.zs:
            y = self.k.power(z, self.low)
            # A first, then D_1,...,D_deg_D. The constant D_0=1 is the
            # augmented column. In characteristic two the signs coincide.
            yield [*consecutive(self.J, R[z], z, self.deg_A+1),
                   *consecutive(self.k, y, y, self.deg_D), 1]

    def interpolate(self, R):
        n = self.deg_A+1
        v = solve(self.J, self._rows(R), n+self.deg_D)
        A, D = trim(v[:n]), trim([1]+v[n:])
        if not A:
            raise ArithmeticError("the interpolated A polynomial is zero")
        p = Polynomials(self.J)
        nu = tuple(p.multiplicity(D, g) for g in self.g)
        mu = tuple(p.multiplicity(A, f) for f in self.f)
        return Round(nu, mu, len(D)-1, len(A)-1)

    def recover(self, table):
        J, N = self.J, self.N
        if not self.zs or any(not 0 < table.get(z, 0) < J.order for z in self.zs):
            raise ValueError("expected nonzero samples on the full trace set")
        first = self.interpolate(table)
        H = 0
        for i, (nu, mu) in enumerate(zip(first.nu, first.mu)):
            u = (self.high_center - nu) % self.high
            v = (self.low_center + mu + 1) % self.low
            H += (self.low*u + v)*self.q**i
        shifted = {z: J.mul(table[z], J.power(f, H)) for z, f in self.factors.items()}
        second = self.interpolate(shifted)
        xp = 0
        for i, (nu, mu) in enumerate(zip(second.nu, second.mu)):
            a, b = nu-1, self.low-mu
            if not (0 <= a < self.high and 0 <= b < self.low):
                raise ArithmeticError("noncanonical shifted digit")
            xp += (self.low*a+b)*self.q**i
        if sum(second.nu) != second.deg_D or sum(second.mu) != second.deg_A:
            raise ArithmeticError("the second pair has extra factors")
        x = (xp-H) % N
        z0 = self.zs[0]
        scalar = J.div(table[z0], J.power(self.factors[z0], x))
        if any(J.mul(scalar, J.power(f, x)) != table[z] for z, f in self.factors.items()):
            raise ArithmeticError("recovered exponent fails the sample check")
        return Recovery(x, scalar, H, first, second)

