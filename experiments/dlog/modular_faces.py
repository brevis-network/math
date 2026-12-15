"""Exact unit-cube integration using a recurrence on faces.

Write q for a complex quadratic and I_j(F) for the integral of q**j/j!
on a face. Encode the moment vector by M_j = S**j j! I_j, with S a
multiple of the coefficient denominator. An edge of parent dimension l
adds the common factor 2**h[l]. All paths through the same dimensions
carry the same extra factor, so they can be added in (Z/2**K Z)[i].

Only vectors pass through the middle-face split. Neither dense transition
matrices nor an expanded Taylor polynomial are constructed. A fixed-size
leaf cache avoids repeated work on small cubes.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from math import factorial, lcm
from operator import index

from flint import fmpq as Q, fmpz

from audit_continuous import face_direction


# Fixed independently of the input dimension and degree.
_LEAF_DIM = 4
_CACHE_LIMIT = 3**_LEAF_DIM


def _valuation(n):
    """Exponent of two in a positive integer."""
    return (n & -n).bit_length() - 1


def _cost(pair):
    return max(_valuation(int(x.q)) for x in pair)


def _face(real, imag, face):
    """Return the free coordinates, edge directions and scalar recurrence."""
    free = tuple(i for i, side in enumerate(face) if side == -1)
    fixed = (0,) + tuple(i+1 for i, side in enumerate(face) if side == 1)
    c, d = (sum((m[i][j] for i in fixed for j in fixed), Q(0))
            for m in (real, imag))
    if not free:
        return (), (), (c, d)
    a = tuple(tuple((real[i+1][j+1], imag[i+1][j+1]) for j in free)
              for i in free)
    half = tuple((sum((real[i+1][j] for j in fixed), Q(0)),
                  sum((imag[i+1][j] for j in fixed), Q(0))) for i in free)
    image, vector = face_direction(a, half)
    if not image:
        # In this case the row uses the next child moment.
        return free, vector, None
    for (u, v), (x, y) in zip(vector, half):
        c -= u*x - v*y
        d -= u*y + v*x
    return free, vector, (2*c, 2*d)


def _scales(real, imag, n):
    """Find S and one nonnegative extra shift per dimension.

    In the ordinary branch, S clears binary denominators in f/(l+2j),
    f=2c-z.T*b. The edge shift clears (side +/- z_i)/(l+2j).
    In the singular branch it clears v_i/(S*(j+1)).
    """
    s = len(real)-1
    height, common = Q(0), 1
    for matrix in (real, imag):
        for row in matrix:
            for x in row:
                common = lcm(common, int(x.q))
                height += abs(x)
    mu = _valuation(common)
    odd = common >> mu
    divisors = [0]
    for dim in range(1, s+1):
        divisors.append(max(_valuation(dim+2*j) for j in range(n+s-dim+1)))
    h = [0]*(s+1)
    singular = [None]*(s+1)
    # Vertices need no scan: common*c is integral at every 0/1 point.
    for face in product((-1, 0, 1), repeat=s):
        if -1 not in face:
            continue
        free, vectors, factor = _face(real, imag, face)
        dim = len(free)
        needed = max(map(_cost, vectors))
        if factor is None:
            singular[dim] = max(singular[dim] or 0, needed)
        else:
            mu = max(mu, divisors[dim] + _cost(factor))
            h[dim] = max(h[dim], divisors[dim] + needed)
    for dim, extra in enumerate(singular):
        if extra is not None:
            h[dim] = max(h[dim], mu+extra+(n+s-dim+1).bit_length()-1)
    return odd, mu, h, divisors, height


@lru_cache(maxsize=4096)
def _correction(bits, odd):
    """Residue of -2**(-bits) modulo a small positive odd divisor."""
    return (-pow(2, -bits, odd)) % odd


@dataclass(frozen=True)
class _Rule:
    dim: int
    shift: int
    denominator: int
    children: tuple
    factor: tuple | None


class _Cube:
    def __init__(self, real, imag, degree):
        self.real, self.imag, self.n = real, imag, degree
        self.s = len(real)-1
        self.odd, self.mu, self.h, self.divisors, height = _scales(real, imag, degree)
        self.scale = self.odd << self.mu

        # Every monomial of total degree <= 2*N integrates to a rational
        # whose denominator divides this power of the least common multiple.
        unit = 1
        for j in range(2, 2*degree+2):
            unit = lcm(unit, j)
        self.unit = unit**self.s
        self.denom = (self.unit * self.scale**degree * factorial(degree)) << sum(self.h)
        # |q| <= height, since we count both off-diagonal entries.
        # |E_N(q)| <= min((1+height)**N, exp(height)).
        ceiling = int(height.ceil())
        extra = min(degree * ceiling.bit_length(), 2*ceiling)
        self.bits = self.denom.bit_length() + extra + 2
        # FLINT avoids slow Python long division for large moduli.
        self.integer = fmpz if self.bits >= 3072 else int
        self.unit = self.integer(self.unit)
        self.mask = (self.integer(1) << self.bits) - 1
        self.cache = {}

    def coefficients(self, pairs):
        """Small integer coefficients with a common odd denominator."""
        terms = [v * multiplier for pair, multiplier in pairs for v in pair]
        denom = lcm(*(int(t.q) for t in terms))
        if not denom & 1:
            raise ArithmeticError("uncleared binary denominator")
        return denom, tuple(self.integer(t.p * (denom // int(t.q))) for t in terms)

    def divide(self, x, y, odd, shift=0):
        """Return 2**shift * (x+i*y) / odd modulo 2**bits.

        For each component add k*2**bits so the numerator is divisible
        by odd. This avoids multiplying by a full bits-wide inverse.
        """
        if odd != 1:
            k = self.bits
            a = _correction(k, odd)
            x = (x + (((x % odd)*a % odd) << k)) // odd
            y = (y + (((y % odd)*a % odd) << k)) // odd
        return (x << shift) & self.mask, (y << shift) & self.mask

    def vertex_base(self, c):
        x0, y0 = (v*self.scale for v in c)
        if x0.q != 1 or y0.q != 1:
            raise ArithmeticError("nonintegral scaled vertex")
        return self.integer(x0.p), self.integer(y0.p)

    def vertex(self, c):
        """Here M_j=(S*c)**j. Keep small signed integer representatives."""
        a, b = self.vertex_base(c)
        x, y = self.integer(1), self.integer(0)
        out = [(x, y)]
        for _ in range(self.n+self.s):
            x, y = a*x-b*y, a*y+b*x
            out.append((x, y))
        return out

    def rule(self, face, edge=None):
        """Prepare the same integral transfer for vector and diagonal traversal."""
        free, vectors, factor = _face(self.real, self.imag, face)
        dim = len(free)
        size = self.n+self.s-dim+1
        offset = int(factor is None)
        if offset:
            e = size.bit_length()-1
            multiplier = 1 << (self.h[dim]-self.mu-e)
        else:
            e = self.divisors[dim]
            multiplier = 1 << (self.h[dim]-e)
        pairs, children = [], []
        for coord, (a, b) in zip(free, vectors):
            if edge is not None and edge[0] != coord:
                continue
            for side in (0, 1):
                if edge is not None and edge[1] != side:
                    continue
                coefficient = (a + (1-offset), b) if side else (-a, -b)
                if not any(coefficient):
                    continue
                pairs.append((coefficient, multiplier))
                children.append(face[:coord]+(side,)+face[coord+1:])
        if not offset:
            pairs.append((factor, self.scale >> e))
        den, nums = self.coefficients(pairs)
        weights = tuple((child, nums[2*i], nums[2*i+1]) for i, child in enumerate(children))
        return _Rule(dim, e, den*self.odd if offset else den, weights,
                     None if offset else nums[-2:])

    def step(self, rule, j, x, y, previous):
        """Finish one moment by cancelling the binary part of the divisor."""
        if rule.factor is None:
            # M_j uses M_{j+1}/(S*(j+1)). Only the odd inverse is needed.
            divisor = j+1
        else:
            # (dim+2j) M_j = boundary_j + j*S*f*M_{j-1}.
            c, d = rule.factor
            u, v = previous
            x, y = x+j*(c*u-d*v), y+j*(c*v+d*u)
            divisor = rule.dim+2*j
        t = _valuation(divisor)
        return self.divide(x, y, rule.denominator*(divisor >> t), rule.shift-t)

    def transition(self, face, edge=None):
        """Apply an edge, or combine all children before forward substitution."""
        rule = self.rule(face, edge)
        size = self.n+self.s-rule.dim+1
        offset = int(rule.factor is None)
        acc = [(0, 0)]*size
        if not rule.children:
            return acc
        for child, a, b in rule.children:
            values = self.complete(child) if edge is None else edge[2]
            for j in range(size):
                x, y = values[j+offset]
                u, v = acc[j]
                acc[j] = u + a*x-b*y, v + a*y+b*x
        previous = (self.integer(0), self.integer(0))
        for j, (x, y) in enumerate(acc):
            previous = acc[j] = self.step(rule, j, x, y, previous)
        return acc

    def diagonal(self):
        """Stream the root in ascending order for the bounded leaf dimension.

        At time k, a face with d free variables computes order j=k-d.
        A singular edge needs order j+1 of a child of dimension d-1,
        already computed at time k. Regular edges use time k-1, as does
        the face's own previous moment. Retain only these two layers.
        """
        if self.s > _LEAF_DIM:
            raise ValueError("diagonal traversal is limited to small cubes")
        root = (-1,)*self.s
        vertices, rules = [], []
        for face in product((-1, 0, 1), repeat=self.s):
            if -1 in face:
                rules.append((face, self.rule(face)))
            else:
                a, b = self.vertex_base(_face(self.real, self.imag, face)[2])
                vertices.append((face, a, b))
        rules.sort(key=lambda item: item[1].dim)
        zero = (self.integer(0), self.integer(0))
        previous = {}
        for k in range(self.n+self.s+1):
            current = {}
            for face, a, b in vertices:
                if not k:
                    current[face] = (self.integer(1), self.integer(0))
                else:
                    x, y = previous[face]
                    current[face] = ((a*x-b*y) & self.mask, (a*y+b*x) & self.mask)
            for face, rule in rules:
                if rule.dim > k:
                    break
                x, y = zero
                for child, a, b in rule.children:
                    u, v = (current if rule.factor is None else previous)[child]
                    x, y = x+a*u-b*v, y+a*v+b*u
                current[face] = self.step(rule, k-rule.dim, x, y, previous.get(face, zero))
            if k >= self.s:
                yield current[root]
            previous = current

    def lift(self, face, target, values):
        """Apply the sum of all path products by a middle-face split."""
        positions = tuple(i for i in range(self.s) if face[i] != target[i])
        if not positions:
            return values
        if len(positions) == 1:
            i = positions[0]
            return self.transition(face, (i, target[i], values))
        return self.split(face, positions, target, values)

    def split(self, face, positions, target=None, values=None):
        """With no target, sum over all vertices below this face.

        Each node of rank r has at most 4**r intermediate choices. The two
        recursive calls are sequential, their ranks at most ceil(r/2).
        Ranks along a branch sum to O(r), giving 2**O(r) total calls and
        only O(log(r+1)) simultaneous working vectors, apart from a
        fixed-size cache and the constant-depth leaf calculation.
        """
        result = None
        for subset in combinations(positions, len(positions)//2):
            sides = (product((0, 1), repeat=len(subset)) if target is None
                     else (tuple(target[j] for j in subset),))
            for choices in sides:
                mid = list(face)
                for i, side in zip(subset, choices):
                    mid[i] = side
                mid = tuple(mid)
                child = (self.complete(mid) if target is None
                         else self.lift(mid, target, values))
                part = self.lift(face, mid, child)
                if result is None:
                    result = part
                else:
                    result = [((a+x) & self.mask, (b+y) & self.mask)
                              for (a, b), (x, y) in zip(result, part, strict=True)]
        return result

    def complete(self, face):
        """Return all moments, including the shifts from dimension 1 up."""
        if face in self.cache:
            return self.cache[face]
        free = tuple(i for i, x in enumerate(face) if x == -1)
        if not free:
            row = self.vertex(_face(self.real, self.imag, face)[2])
        elif len(free) <= _LEAF_DIM:
            row = self.transition(face)
        else:
            return self.split(face, free)
        if len(self.cache) >= _CACHE_LIMIT:
            self.cache.pop(next(iter(self.cache)))
        self.cache[face] = row
        return row

    def compute(self):
        terms = self.complete((-1,)*self.s)
        x = y = self.integer(0)
        # Horner alignment. After order j, each earlier integral I_i has
        # acquired S**j * j! and the same extra factor 2**sum(h).
        for j, (a, b) in enumerate(terms):
            scale = self.integer(self.scale*j)
            x = (a + scale*x) & self.mask
            y = (b + scale*y) & self.mask

        return Q(self.centered(x), self.denom), Q(self.centered(y), self.denom)

    def centered(self, v):
        half = self.integer(1) << (self.bits-1)
        return ((v*self.unit + half) & self.mask) - half

    def rows(self):
        """Recover the divided moments in descending order with one traversal.

        At row j the denominator is unit * 2**sum(h) * S**j * j!.
        This divides the final denominator. Each individual moment has
        magnitude at most min((1+height)**n, exp(height)), so the same
        modular width used for the Taylor sum also works for every row.
        """
        terms = self.complete((-1,)*self.s)
        den = self.integer(self.denom)
        for j in range(self.n, -1, -1):
            x, y = terms[j]
            yield j, self.centered(x), self.centered(y), den
            if j:
                den //= self.scale*j

    def scaled(self, scalar, *, stream=True):
        """Evaluate the exact moment polynomial at a rational scalar.

        Row j represents z_j / D_j with D_j = unit * 2**sum(h) * S**j * j!.
        For a/b = scalar, a segment [l,r) returns the numerator of
        sum(I_j * (a/b)**(j-l)) on D_(r-1) * b**(r-1-l). Its third
        component aligns the denominator of the preceding segment.
        Delay powers of two until the shift. Binary splitting keeps
        the large scalar denominator out of all face computations.
        """
        if stream and self.s <= _LEAF_DIM:
            terms = self.diagonal()
        else:
            terms = iter(self.complete((-1,)*self.s))
            self.cache.clear()
        a, b = scalar.p, scalar.q
        shift = _valuation(int(b))
        odd = b >> shift
        base = odd*self.scale
        powers = {}

        def segment(lo, hi):
            if hi-lo == 1:
                # Left subtree first, so the stream is read in increasing order.
                x, y = next(terms)
                return self.centered(x), self.centered(y), lo*base
            mid = (lo+hi)//2
            x, y, left = segment(lo, mid)
            u, v, right = segment(mid, hi)
            if mid-lo not in powers:
                powers[mid-lo] = a**(mid-lo)
            weight = powers[mid-lo]
            bits = (hi-mid)*shift
            return ((x*right << bits) + u*weight, (y*right << bits) + v*weight,
                    left*right)

        x, y, _ = segment(0, self.n+1)
        del segment
        if next(terms, None) is not None:
            raise ArithmeticError("unexpected extra root moment")
        den = (self.denom * odd**self.n) << (shift*self.n)
        return Q(x, den), Q(y, den)


def _inputs(real, imag, degree):
    """Normalize the symmetric homogeneous matrices for all interfaces."""
    degree = index(degree)
    size = len(real)
    if (degree < 0 or size == 0 or len(imag) != size
            or any(len(row) != size for m in (real, imag) for row in m)):
        raise ValueError("expected equally sized nonempty squares and nonnegative degree")
    real, imag = (tuple(tuple(Q(v) for v in row) for row in m) for m in (real, imag))
    if any(m[i][j] != m[j][i] for m in (real, imag)
           for i in range(size) for j in range(i)):
        raise ValueError("both homogeneous matrices must be symmetric")
    return real, imag, degree


def moment_rows(real, imag, degree):
    """Yield (j, x, y, d) with (x+i*y)/d = integral(q**j/j!) exactly.

    The order runs from degree through zero for Horner evaluation.
    The rational matrices define q in the same convention as
    integrate_polynomial. A scalar such as pi can be applied later.
    """
    real, imag, degree = _inputs(real, imag, degree)
    if not degree:
        return iter(((0, 1, 0, 1),))
    return _Cube(real, imag, degree).rows()


def integrate_scaled(real, imag, degree, scalar, *, stream=True):
    """Return the exact integral of E_degree(scalar*q) for rational scalar.

    stream=False retains the full vectors for a traversal comparison.
    """
    real, imag, degree = _inputs(real, imag, degree)
    scalar = Q(scalar)
    if not degree or not scalar:
        return Q(1), Q(0)
    return _Cube(real, imag, degree).scaled(scalar, stream=stream)


def integrate_polynomial(real, imag, degree):
    """Return (Re, Im) as fmpq for the exact integral of E_degree(q).

    q = (1,x).T * (real + i*imag) * (1,x) uses symmetric homogeneous
    rational matrices, with all factors such as an approximation to pi
    already included. The unit cube may have dimension zero.
    """
    real, imag, degree = _inputs(real, imag, degree)
    if not degree:
        return Q(1), Q(0)
    return _Cube(real, imag, degree).compute()
