"""Ordinary elliptic curves and the cyclic quotient of §3 and §7.

All points are affine pairs, except O which is None. The groups T and T1
are represented on the original curves over k2 and fixed by -Frobenius.
"""

from dataclasses import dataclass
from functools import cached_property

from .binary import Extension, Polynomials, Quadratic
from .kernel import solve

O = None


def neg(P):
    return O if P is O else (P[0], P[0] ^ P[1])


def point_key(P):
    return (-1, -1) if P is O else P


def sign_key(P):
    return min((P, neg(P)), key=point_key)


def conjugate(P, k2):
    return O if P is O else (k2.bar(P[0]), k2.bar(P[1]))


def sigma(P, k2):
    return neg(conjugate(P, k2))


@dataclass(frozen=True)
class Curve:
    """y^2+x*y=x^3+A*x^2+B,  B != 0."""
    field: object
    A: int
    B: int

    def __post_init__(self):
        if not (0 <= self.A < self.field.order and 0 < self.B < self.field.order):
            raise ValueError("invalid ordinary curve coefficients")

    def over(self, big):
        return Curve(big, self.A, self.B)

    def contains(self, P):
        if P is O:
            return True
        x, y = P
        f = self.field.mul
        return f(y, y ^ x) == (f(f(x, x), x ^ self.A) ^ self.B)

    def fiber(self, x):
        k = self.field
        if x == 0:
            yield (0, k.sqrt(self.B))
            return
        t = x ^ self.A ^ k.div(self.B, k.square(x))
        v = k.artin_schreier(t)
        if v is not None:
            y = k.mul(x, v)
            yield (x, y)
            yield (x, y ^ x)

    def points(self):
        yield O
        for x in range(self.field.order):
            yield from self.fiber(x)

    def add(self, P, Q):
        if P is O:
            return Q
        if Q is O:
            return P
        k = self.field
        x, y = P
        u, v = Q
        if x == u:
            if y != v or not x:
                return O
            slope = x ^ k.div(y, x)
        else:
            slope = k.div(y ^ v, x ^ u)
        z = k.square(slope) ^ slope ^ x ^ u ^ self.A
        return z, k.mul(slope, x ^ z) ^ y ^ z

    def scale(self, n, P):
        if n < 0:
            return self.scale(-n, neg(P))
        R = O
        while n:
            if n & 1:
                R = self.add(R, P)
            n >>= 1
            if n:
                P = self.add(P, P)
        return R

    def multiples(self, P, n):
        U = O
        for _ in range(n):
            yield U
            U = self.add(U, P)

    def exact_order(self, P, d):
        # d is small. No integer factorization needed.
        if d < 1:
            return False
        U = O
        for i in range(1, d+1):
            U = self.add(U, P)
            if U is O:
                return i == d
        return False

    def twist_group(self, k2):
        E2 = self.over(k2)
        # x(-pi(t))=x(t) implies x is in k.
        yield O
        for x in range(self.field.order):
            for P in E2.fiber(x):
                if sigma(P, k2) == P:
                    yield P


def choose_curve(k, d, *, require_four=False, group_order=None):
    """Search ordinary models with a specified shift and optional exact count."""
    if d < 3:
        raise ValueError("a shift of order at least three is required")
    # Only the trace of A changes its k-isomorphism class.
    for A in (0, Quadratic(k).trace_one):
        for B in range(1, k.order):
            E = Curve(k, A, B)
            points = list(E.points())
            if group_order is not None and len(points) != group_order:
                continue
            if len(points) % d or (require_four and len(points) % 4):
                continue
            for P in points:
                if E.exact_order(P, d):
                    return E, P
    raise ArithmeticError("no curve with this shift in the specified field")


class Quotient:
    """An explicit elliptic quotient by the constant subgroup H=<Q>.

    We choose the point R in the target first. Its preimages give a
    generator of the *same* subgroup H, which can differ from Q.
    """

    def __init__(self, E, Q, d, marked=None):
        if d < 3 or not E.contains(Q) or not E.exact_order(Q, d):
            raise ValueError("invalid cyclic subgroup")
        self.E, self.d, self.Q = E, d, Q
        self.k, self.k2 = E.field, Quadratic(E.field)
        self.H = tuple(E.multiples(Q, d))
        self.E2 = E.over(self.k2)
        self.a4, self.E1 = self._fit()
        self.E12 = self.E1.over(self.k2)
        self.K = {self.image(P) for P in self.E.points()}
        self.G = tuple(self.E1.points())
        if len(self.G) != d*len(self.K) or not self.K.issubset(self.G):
            raise ArithmeticError("quotient point counts disagree")
        for R in self.G if marked is None else (marked,):
            if R not in self.G:
                continue
            cosets = {self.E1.add(U, V): j
                      for j, U in enumerate(self.E1.multiples(R, d))
                      for V in self.K}
            if len(cosets) == len(self.G):
                self.R = R
                self.iota = cosets
                break
        else:
            raise ValueError("no marked generator of the quotient")
        self.J = Extension(self.k, self.fiber_polynomial())
        self.alpha = self.J.generator

    def raw(self, P, curve):
        """Untranslated sums of x and y over the H-orbit."""
        if P in self.H:
            return O
        X = Y = 0
        for h in self.H:
            x, y = curve.add(P, h)
            X ^= x
            Y ^= y
        return X, Y

    def _fit(self):
        # Negation sends (X,Y) to (X,Y+X). The model therefore has
        # Y^2+X*Y=X^3+a2*X^2+a4*X+a6. Use three distinct X values.
        # Tiny toy curves may need samples from the quadratic extension.
        rows = {}
        for C in (self.E, self.E2):
            for P in C.points():
                image = self.raw(P, C)
                if image is O:
                    continue
                x, y = image
                if x in rows:
                    continue
                f = self.k2.mul
                xx = f(x, x)
                rows[x] = [xx, x, 1, f(y, y ^ x) ^ f(x, xx)]
                if len(rows) == 3:
                    a2, a4, a6 = solve(self.k2, rows.values(), 3)
                    if max(a2, a4, a6) >= self.k.order:
                        raise ArithmeticError("quotient coefficients do not descend")
                    # Replace Y by Y+a4. X and its fibers stay unchanged.
                    return a4, Curve(self.k, a2, a6 ^ self.k.square(a4))
        raise ArithmeticError("not enough distinct quotient coordinates")

    def image(self, P, curve=None):
        """phi(P). Optional curve specifies a compatible larger field."""
        raw = self.raw(P, self.E2 if curve is None else curve)
        if raw is O:
            return O
        return raw[0], raw[1] ^ self.a4

    def fiber_polynomial(self):
        """Clear denominators of R_H(X)+x(R*) in k[X]."""
        p = Polynomials(self.k)
        D = [1]
        xs = sorted({P[0] for P in self.H if P is not O and P[0]})
        factors = {x: [self.k.square(x), 0, 1] for x in xs}
        for factor in factors.values():
            D = p.mul(D, factor)
        num = [self.R[0], 1] if self.d % 2 else [self.k.sqrt(self.E.B), self.R[0], 1]
        out = p.mul(num, D)
        for x in xs:
            cofactor, rem = p.divrem(D, factors[x])
            if rem:
                raise ArithmeticError("denominator is not exact")
            shift = [0] if self.d % 2 else [0, 0]
            out = p.add(out, shift + p.scale(cofactor, x))
        if len(out) != self.d + 1 or out[-1] != 1:
            raise ArithmeticError("incorrect degree of the fiber")
        return out

    def preimage(self):
        """Find P over R* for testing. The main algorithm needs only x(P)."""
        big = self.E.over(self.J)
        return next(P for P in big.fiber(self.alpha) if self.image(P, big) == self.R)

    def verify_orbit(self):
        """Verify the marked image and full shift orbit in the auxiliary field."""
        P = self.preimage()
        k, J, curve = self.k, self.J, self.E.over(self.J)
        pi = lambda U: (J.power(U[0], k.order), J.power(U[1], k.order))
        delta = curve.add(pi(P), neg(P))
        if delta not in self.H or not self.E.exact_order(delta, self.d):
            raise ArithmeticError("the Frobenius shift does not generate H")
        x_set = set()
        V = P
        for _ in range(self.d):
            x_set.add(V[0])
            nxt = pi(V)
            if curve.add(V, delta) != nxt:
                raise ArithmeticError("the Frobenius orbit is inconsistent")
            V = nxt
        if V != P or len(x_set) != self.d:
            raise ArithmeticError("the horizontal coordinate lacks full degree")
        return delta

    @cached_property
    def T(self):
        return tuple(self.E.twist_group(self.k2))

    @cached_property
    def T1(self):
        return tuple(self.E1.twist_group(self.k2))

    @cached_property
    def Gamma(self):
        points = tuple(self.E12.points())
        if len(points) != len(self.T1)*len(self.G):
            raise ArithmeticError("quadratic point count mismatch")
        return points

