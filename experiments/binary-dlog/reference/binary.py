"""Deterministic binary fields, polynomials, and split root finding.

A field element is a nonnegative integer encoding consecutive basis digits.
The constant coefficient is always in the least significant bits.
Polynomials are lists of coefficients in ascending order, with [] denoting zero.
"""

from functools import cached_property
from itertools import count


def binary_remainder(a, b):
    if not b:
        raise ZeroDivisionError
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def binary_gcd(a, b):
    while b:
        a, b = b, binary_remainder(a, b)
    return a


class Field:
    def power(self, x, e):
        if e < 0:
            x, e = self.inv(x), -e
        y = 1
        while e:
            if e & 1:
                y = self.mul(y, x)
            x = self.square(x)
            e >>= 1
        return y

    def square(self, x):
        return self.mul(x, x)

    def inv(self, x):
        if not x:
            raise ZeroDivisionError("zero has no multiplicative inverse")
        if x == 1:
            return 1
        return self.power(x, self.order - 2)

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def sqrt(self, x):
        return self.power(x, self.order >> 1)

    def trace(self, x):
        y = 0
        for _ in range(self.bits):
            y ^= x
            x = self.square(x)
        if y > 1:
            raise ArithmeticError("absolute trace is not binary")
        return y

    @cached_property
    def as_basis(self):
        """Echelon columns for the binary linear map u -> u^2+u."""
        basis = {}
        for i in range(self.bits):
            u = 1 << i
            a = u ^ self.square(u)
            while a:
                j = a.bit_length() - 1
                if j not in basis:
                    basis[j] = (a, u)
                    break
                v, w = basis[j]
                a ^= v
                u ^= w
        return basis

    def artin_schreier(self, t):
        """One solution to u^2+u=t, or None if there is none."""
        u = 0
        while t:
            pair = self.as_basis.get(t.bit_length()-1)
            if pair is None:
                return None
            t ^= pair[0]
            u ^= pair[1]
        return u


class Binary(Field):
    def __init__(self, modulus, *, check=True):
        if not isinstance(modulus, int) or modulus < 2:
            raise ValueError("a binary field needs a polynomial of positive degree")
        self.bits = modulus.bit_length()-1
        self.order = 1 << self.bits
        self.modulus = modulus
        if check and not self.irreducible():
            raise ValueError("the defining binary polynomial is reducible")

    def mul(self, a, b):
        y = 0
        while b:
            if b & 1:
                y ^= a
            b >>= 1
            a <<= 1
            if a & self.order:
                a ^= self.modulus
        return y

    def irreducible(self):
        # A reducible polynomial has an irreducible factor of degree <= bits/2.
        t = binary_remainder(2, self.modulus)
        u = t
        for _ in range(1, self.bits//2 + 1):
            u = self.square(u)
            if binary_gcd(u ^ t, self.modulus) != 1:
                return False
        return True

    @staticmethod
    def first(bits):
        if bits < 1:
            raise ValueError("expected positive degree")
        for modulus in range((1 << bits) + 1, 2 << bits, 2):
            k = Binary(modulus, check=False)
            if k.irreducible():
                return k
        raise ArithmeticError("irreducible polynomial not found")


class Quadratic(Field):
    """The field k[w] with w^2+w=trace_one. The low digit is in k."""

    def __init__(self, k):
        self.base = k
        self.q = k.order
        self.bits = 2*k.bits
        self.order = self.q**2
        self.trace_one = next(1 << i for i in range(k.bits) if k.trace(1 << i))
        self.w = self.q

    def mul(self, a, b):
        f = self.base.mul
        u, x = divmod(a, self.q)
        v, y = divmod(b, self.q)
        xy, uv = f(x, y), f(u, v)
        return (xy ^ f(uv, self.trace_one)) | ((f(x ^ u, y ^ v) ^ xy) * self.q)

    def bar(self, a):
        return a ^ (a // self.q)

    def norm(self, a):
        return self.mul(a, self.bar(a))

    def inv(self, a):
        return self.mul(self.bar(a), self.base.inv(self.norm(a)))


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


class Polynomials:
    def __init__(self, k):
        self.k = k

    @staticmethod
    def add(a, b):
        z = a[:] + [0]*max(0, len(b)-len(a))
        for i, c in enumerate(b):
            z[i] ^= c
        return trim(z)

    def mul(self, a, b):
        z = [0]*(len(a)+len(b)-1)
        for i, c in enumerate(a):
            if c:
                for j, e in enumerate(b):
                    if e:
                        z[i+j] ^= self.k.mul(c, e)
        return trim(z)

    def scale(self, a, b):
        return trim([self.k.mul(x, b) for x in a])

    def divrem(self, a, b):
        if not b or not b[-1]:
            raise ZeroDivisionError("zero polynomial or untrimmed divisor")
        a = trim(a[:])
        q = [0]*max(0, len(a)+1-len(b))
        lead = self.k.inv(b[-1])
        while len(a) >= len(b):
            i = len(a)-len(b)
            q[i] = c = self.k.mul(a[-1], lead)
            for j, x in enumerate(b):
                a[i+j] ^= self.k.mul(x, c)
            trim(a)
        return trim(q), a

    def gcd(self, a, b):
        while b:
            a, b = b, self.divrem(a, b)[1]
        return self.scale(a, self.k.inv(a[-1])) if a else []

    def evaluate(self, a, x):
        y = 0
        for c in reversed(a):
            y = self.k.mul(x, y) ^ c
        return y

    def root_of_split(self, f):
        """A root of a squarefree, completely split polynomial in k[X].

        Trace pairings with a binary basis separate all different roots.
        Taking a gcd with a nonconstant trace polynomial splits a factor.
        """
        f = trim(list(f))
        if len(f) <= 1:
            raise ValueError("expected a nonconstant split polynomial")
        for i in range(self.k.bits):
            if len(f) == 2:
                break
            z = [0, 1 << i]
            tr = []
            for _ in range(self.k.bits):
                tr = self.add(tr, z)
                z = self.divrem(self.mul(z, z), f)[1]
            h = self.gcd(f, tr)
            if 1 < len(h) < len(f):
                q, r = self.divrem(f, h)
                assert not r
                f = min((h, q), key=len)
        if len(f) != 2:
            raise ValueError("expected a squarefree polynomial splitting in the field")
        return self.k.div(f[0], f[1])

    def multiplicity(self, a, factor):
        if not a:
            raise ValueError("multiplicity of the zero polynomial is undefined")
        for i in count():
            a, r = self.divrem(a, factor)
            if r:
                return i


class Extension(Field):
    """A monic irreducible over an explicit base field, in the power basis."""

    def __init__(self, k, f):
        if len(f) < 2 or f[-1] != 1 or any(not 0 <= x < k.order for x in f):
            raise ValueError("invalid monic modulus")
        self.base = k
        self.poly = Polynomials(k)
        self.f = list(f)
        self.degree = len(f)-1
        self.bits = k.bits*self.degree
        self.order = 1 << self.bits
        self.generator = k.order if self.degree > 1 else f[0]

    def digits(self, x):
        a = []
        while x:
            x, r = divmod(x, self.base.order)
            a.append(r)
        return a

    def pack(self, a):
        y = 0
        for x in reversed(a):
            y = y*self.base.order + x
        return y

    def mul(self, x, y):
        if x == 0 or y == 0:
            return 0
        if x == 1 or y == 1:
            return y if x == 1 else x
        a = self.poly.mul(self.digits(x), self.digits(y))
        d = self.degree
        while len(a) > d:
            i = len(a) - d - 1
            c = a.pop()
            if c:
                for j in range(d):
                    a[i+j] ^= self.base.mul(c, self.f[j])
        return self.pack(a)


def embed_root(modulus, big):
    """Image of X in the big field for an irreducible binary modulus."""
    f = [(modulus >> i) & 1 for i in range(modulus.bit_length())]
    return Polynomials(big).root_of_split(f)


def evaluate_binary(x, root, big):
    y = 0
    for i in range(x.bit_length()-1, -1, -1):
        y = big.mul(y, root) ^ ((x >> i) & 1)
    return y
