"""Binary linear algebra with several field coefficients per Python integer.

Lane i contains the coefficient at column i. The lane product used below
is multiplication of the entire vector by a single element of the field.
This auxiliary implementation is used for the 40-bit finite certificate.
"""

from .binary import Binary


class Packed:
    def __init__(self, field, width):
        if not isinstance(field, Binary) or width < 1:
            raise ValueError("expected a binary polynomial basis and positive width")
        self.field, self.width = field, width
        self.bits = b = field.bits
        self.mask = (1 << b)-1
        self.low = field.modulus ^ (1 << b)
        self.ones = ((1 << (b*width))-1)//self.mask
        self.msb = self.ones << (b-1)

    def pack(self, v):
        a = 0
        for i, x in enumerate(v):
            if i >= self.width or not 0 <= x <= self.mask:
                raise ValueError("invalid lane")
            a |= x << (i*self.bits)
        return a

    def at(self, v, j):
        return (v >> (j*self.bits)) & self.mask

    def unpack(self, v):
        return [self.at(v, j) for j in range(self.width)]

    def xtime(self, v):
        top = v & self.msb
        # The products of distinct top bits with the low polynomial
        # have disjoint supports. Ordinary integer multiplication suffices.
        return ((v ^ top) << 1) ^ ((top >> (self.bits-1))*self.low)

    def scale(self, v, scalar):
        if not 0 <= scalar <= self.mask:
            raise ValueError("scalar out of range")
        y = 0
        while scalar:
            if scalar & 1:
                y ^= v
            scalar >>= 1
            if scalar:
                v = self.xtime(v)
        return y

    def axpy_table(self, v):
        """Lists for multiplying the same vector by many scalars."""
        tables = []
        for j in range(0, self.bits, 4):
            t = [0]
            for _ in range(min(4, self.bits-j)):
                t += [x ^ v for x in t]
                v = self.xtime(v)
            tables.append(t)
        return tables

    @staticmethod
    def product(tables, a):
        y = 0
        for t in tables:
            y ^= t[a & 15]
            a >>= 4
        return y

    def rref(self, rows):
        """Reduced row echelon form with the pivot columns in ascending order."""
        rows = list(rows)
        pivots = []
        for c in range(self.width):
            offset, i = c*self.bits, len(pivots)
            j = next((h for h in range(i, len(rows)) if (rows[h] >> offset) & self.mask), None)
            if j is None:
                continue
            v = self.scale(rows[j], self.field.inv(self.at(rows[j], c)))
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = v
            table = self.axpy_table(v)
            for h, w in enumerate(rows):
                a = (w >> offset) & self.mask
                if a and h != i:
                    rows[h] ^= self.product(table, a)
            pivots.append(c)
        if any(rows[len(pivots):]):
            raise ArithmeticError("nonzero residual after elimination")
        return dict(zip(pivots, rows))

    def kernel(self, rows):
        """An explicit kernel basis, vectors packed in the input coordinates."""
        pivots = self.rref(rows)
        out = []
        for j in range(self.width):
            if j not in pivots:
                v = 1 << (j*self.bits)
                for i, row in pivots.items():
                    v |= self.at(row, j) << (i*self.bits)
                out.append(v)
        return out

    def increases(self, rows):
        """Indices at which the span of an ordered list of rows increases."""
        basis = {}
        for j, v in enumerate(rows):
            while v:
                i = ((v & -v).bit_length()-1)//self.bits
                pivot = basis.get(i)
                if pivot is None:
                    basis[i] = self.scale(v, self.field.inv(self.at(v, i)))
                    yield j
                    break
                v ^= self.scale(pivot, self.at(v, i))

    def degree_basis(self, kernel, size_D):
        """One basis adapted to both degree filtrations of pairs (D,A).

        Both component projections must be injective. Remove leading terms
        of D first, then process in increasing D degree to remove equal
        leading A degrees without ever increasing a D degree.
        """
        shift = size_D*self.bits
        dmask = (1 << shift)-1
        by_D = {}
        for v in kernel:
            while v & dmask:
                d = ((v & dmask).bit_length()-1)//self.bits
                if d not in by_D:
                    by_D[d] = self.scale(v, self.field.inv(self.at(v, d)))
                    break
                v ^= self.scale(by_D[d], self.at(v, d))
            else:
                raise ArithmeticError("D projection is not injective")
        by_A = {}
        for d, v in sorted(by_D.items()):
            while v >> shift:
                a = (v.bit_length()-1)//self.bits
                if a not in by_A:
                    by_A[a] = self.scale(v, self.field.inv(self.at(v, a)))
                    yield d, a-size_D, by_A[a]
                    break
                v ^= self.scale(by_A[a], self.at(v, a))
            else:
                raise ArithmeticError("A projection is not injective")

