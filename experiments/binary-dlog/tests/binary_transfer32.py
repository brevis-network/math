"""Common arithmetic, transfer and full-grid decoder for binary160.py and binary200.py."""

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.binary import Binary, Polynomials, Quadratic, embed_root, evaluate_binary
from reference.curves import Curve, Quotient, neg
from reference.kernel import solve
from reference.filtered import taylor
from reference.packed import Packed
from reference.sections import roots
from reference.solve import combine_components, strip_primes

S, Q = 32, 1024


@dataclass(frozen=True)
class Parameters:
    bits: int
    curve_b: int
    shift: tuple[int, int]
    cutoff: int
    plus: tuple[int, ...]
    minus: tuple[int, ...]
    plus_seeds: tuple[int, ...]
    minus_shift: int

    @property
    def degree(self):
        return self.bits // 10

    @property
    def factors(self):
        return self.plus + self.minus

    @property
    def modulus(self):
        return prod(self.factors)

    def groups(self):
        """Group primes with the same complementary shift of base-1024 digits."""
        by_shift = {}
        for p in self.factors:
            k = next(i for i in range(1, self.degree//2+1)
                     if self.degree % (2*i) == 0 and pow(S, 2*i, p) == p-1)
            by_shift.setdefault(k, []).append(p)
        return by_shift


class WindowField(Binary):
    """Binary arithmetic modulo T^n+T^5+T^3+T^2+1 for n in {160,200}."""

    def __init__(self, bits):
        assert bits in (160, 200)
        self.mask = (1 << bits)-1
        self.wide = [sum(((x >> j) & 1) << (2*j) for j in range(8)).to_bytes(2, "little")
                     for x in range(256)]
        super().__init__((1 << bits)+45)

    def reduce(self, x):
        # Two folds suffice for products of two reduced polynomial representatives.
        h = x >> self.bits
        x = (x & self.mask) ^ h ^ (h << 2) ^ (h << 3) ^ (h << 5)
        h = x >> self.bits
        return (x & self.mask) ^ h ^ (h << 2) ^ (h << 3) ^ (h << 5)

    def square(self, x):
        z = b"".join(self.wide[i] for i in x.to_bytes(self.bits//8, "little"))
        return self.reduce(int.from_bytes(z, "little"))

    def mul(self, a, b):
        x = a << 1
        y = a << 2
        z = a << 3
        b0 = (0, a, x, a ^ x, y, a ^ y, x ^ y, a ^ x ^ y)
        v = b0 + (z, a ^ z, x ^ z, a ^ x ^ z, y ^ z, a ^ y ^ z, x ^ y ^ z, a ^ x ^ y ^ z)
        out = 0
        for i in range((b.bit_length()-1) // 4, -1, -1):
            out = (out << 4) ^ v[(b >> (4*i)) & 15]
        return self.reduce(out)

    def inv(self, x):
        if not x:
            raise ZeroDivisionError
        y, r, s = self.modulus, 1, 0
        while x != 1:
            shift = x.bit_length()-y.bit_length()
            if shift < 0:
                x, y, r, s, shift = y, x, s, r, -shift
            x ^= y << shift
            r ^= s << shift
        return self.reduce(r)


class ResidueRows:
    """Packed forward elimination. Every chosen pivot must be a unit."""

    def __init__(self, width, p):
        self.width, self.p = width, p
        self.bytes = (width*p*p + p).bit_length() // 8 + 1
        self.bits = 8*self.bytes
        self.mask = (1 << self.bits)-1
        self.pivots = {}

    def pack(self, xs):
        return int.from_bytes(b"".join((x % self.p).to_bytes(self.bytes, "little") for x in xs),
                              "little")

    def unpack(self, x, n):
        mask, bits = self.mask, self.bits
        return [(x >> (bits*j)) & mask for j in range(n)]

    def insert(self, row):
        x = self.pack(row)
        for i in range(self.width):
            a = (x & self.mask) % self.p
            if a:
                if i not in self.pivots:
                    if gcd(a, self.p) != 1:
                        return
                    v = pow(a, -1, self.p)
                    self.pivots[i] = self.pack(t*v for t in self.unpack(x, self.width-i))
                    return
                # Accumulate at most width products below p^2 in each lane.
                x += (self.p-a)*self.pivots[i]
            x >>= self.bits

    def line(self):
        assert len(self.pivots) == self.width-1
        x = [0]*self.width
        for i in reversed(range(self.width)):
            if i in self.pivots:
                a = self.unpack(self.pivots[i], self.width-i)
                x[i] = -sum(u*v for u, v in zip(a, x[i:], strict=True)) % self.p
            else:
                x[i] = 1
        return x


def crt(values, moduli):
    x, n = 0, 1
    for a, p in zip(values, moduli, strict=True):
        x += n*((a-x)*pow(n, -1, p) % p)
        n *= p
    return x


class Presentation:
    def __init__(self, params):
        self.params = params
        M, D = (1 << params.bits)-1, params.degree
        assert params.bits in (160, 200) and params.bits == 10*D
        self.small, large = strip_primes(M, params.cutoff)
        factors = params.factors
        assert large == params.modulus and len(set(factors)) == len(factors)
        assert all(p > params.cutoff and all(p % i for i in range(2, isqrt(p)+1)) for p in factors)
        self.k = k = Binary(37)
        self.K = K = Quadratic(k)
        self.F = F = WindowField(params.bits)
        root = embed_root(k.modulus, F)
        small = [evaluate_binary(i, root, F) for i in range(S)]
        w = F.artin_schreier(small[K.trace_one])
        self.zs = zs = [small[i % S] ^ F.mul(w, small[i//S]) for i in range(Q)]
        assert len(set(zs)) == Q and all(F.power(x, Q) == x for x in zs)
        B = params.curve_b
        self.C = k.sqrt(B)
        E = Curve(k, 0, B)
        R = params.shift
        assert E.contains(R) and E.exact_order(R, 2*D) and len(list(E.points())) == 2*D
        quotient = Quotient(E, R, 2*D)
        equation = [small[x] for x in quotient.J.f]
        self.alpha = Polynomials(F).root_of_split(equation)
        curve = Curve(F, 0, small[B])
        U = next(curve.fiber(self.alpha))
        shift = curve.add(tuple(F.power(v, S) for v in U), neg(U))
        assert shift == tuple(small[x] for x in R)
        a, b = R[0], E.add(R, R)[0]
        h = k.mul(a, b)
        X = self.alpha
        Z = F.power(X, S)
        assert len({F.power(X, S**i) for i in range(2*D)}) == 2*D
        assert F.mul(X, F.power(X, S**D)) == small[self.C]
        P = F.mul(X, Z) ^ small[h]
        xm, xp = F.power(X, S**(2*D-1)), F.power(X, Q)
        assert P
        assert F.mul(P, xm) == F.mul(small[a], F.mul(small[a], X) ^ F.mul(small[b], Z))
        assert F.mul(P, xp) == F.mul(small[a], F.mul(small[b], X) ^ F.mul(small[a], Z))
        assert F.mul(F.mul(P, xm), xp) == small[B] ^ F.mul(small[h], F.mul(X, Z))
        self.circles = {}
        for y in [None, *range(Q)]:
            if y is None:
                form = (1, 0, h)
            else:
                n = K.norm(y)
                t = K.mul(a, K.mul(a, K.bar(y)) ^ K.mul(b, y))
                form = (n ^ h, t, B ^ K.mul(h, n))
            self.circles[y] = dict(roots(K, form))
            assert sum(self.circles[y].values()) == S+1
        self.construct_relations()
        self.check_relations()

    def construct_relations(self):
        """Construct the positive and negative relations from their small parameters."""
        F, K, X, zs = self.F, self.K, self.alpha, self.zs
        C = self.C
        poly, big = Polynomials(K), Polynomials(F)
        t = X ^ F.div(zs[C], X)
        half = self.params.degree//2
        orbit = [F.power(t, Q**i) for i in range(half)]
        assert len(set(orbit)) == half and F.power(orbit[-1], Q) == t
        g = [1]
        for r in orbit:
            g = big.mul(g, [r, 1])
        reverse = {z: i for i, z in enumerate(zs)}
        g = [reverse[x] for x in g]
        print(f"alpha={X} g={g}", flush=True)

        def split(f):
            assert f
            out = []
            for a in range(Q):
                while len(f) > 1 and not poly.evaluate(f, a):
                    f, rem = poly.divrem(f, [a, 1])
                    assert not rem
                    out.append(a)
                if len(f) == 1:
                    return out
            raise ArithmeticError("the certificate polynomial does not split")

        def image(i):
            return i ^ K.div(C, i)

        inv = {image(i): i for i in range(1, Q)}
        left = list(self.params.plus_seeds)
        divisor = [1]
        for a in left:
            divisor = poly.mul(divisor, [image(a), 1])
        quotient, remainder = poly.divrem(g, divisor)
        assert poly.add(poly.mul(quotient, divisor), remainder) == g
        self.plus_left = left + [inv[x] for x in split(quotient)]
        self.plus_right = [inv[x] for x in split(remainder)]

        def mul(v, w):
            return poly.divrem(poly.mul(v, w), g)[1]

        # In K[T]/g take v_i = alpha^i + (C/alpha)^i.
        # Doubling computes (v_i,v_{i+1},C^i) at the prescribed shift.
        T = [0, 1]
        v, z, c = [], T, 1
        for bit in bin(self.params.minus_shift)[2:]:
            mid = poly.add(mul(v, z), poly.scale(T, c))
            c = K.square(c)
            if bit == "0":
                v, z = mul(v, v), mid
            else:
                v, z, c = mid, mul(z, z), K.mul(c, C)
        terms = [v, z]
        for _ in range(half-1):
            terms.append(poly.add(mul(T, terms[-1]), poly.scale(terms[-2], C)))
        rows = zip(*(v + [0]*(half-len(v)) for v in terms), strict=True)
        coefficients = solve(K, rows, half)
        self.minus_roots = split(coefficients+[1])
        print(f"positive factors {self.plus_left} / {self.plus_right}", flush=True)
        print(f"negative shift={self.params.minus_shift} factors={self.minus_roots}", flush=True)

    def check_relations(self):
        F, X, zs = self.F, self.alpha, self.zs
        C = zs[self.C]
        t = X ^ F.div(C, X)

        def evaluate(indices):
            v = 1
            for j in indices:
                v = F.mul(v, t ^ zs[j] ^ F.div(C, zs[j]))
            return v

        assert F.power(F.div(evaluate(self.plus_left), evaluate(self.plus_right)), Q-1) == 1
        z = F.power(X, self.params.minus_shift)
        for j in self.minus_roots:
            z = F.mul(z, X ^ zs[j])
        assert z and F.power(z, S**self.params.degree) == z

    def J(self, x):
        return 0 if x is None else None if x == 0 else self.K.div(self.C, x)

    def bar(self, x):
        return None if x is None else self.K.bar(x)

    def system(self, sign):
        p = prod(self.params.plus if sign == 1 else self.params.minus)
        assert pow(S, self.params.degree, p) == sign % p
        labels = {}
        size = 0
        for x in self.circles:
            if x in labels:
                continue
            y = self.J(x)
            assert self.J(y) == x
            if (x == y and sign < 0) or (x is None and sign > 0):
                labels[x] = labels[y] = (0, 0)
            else:
                labels[x], labels[y] = (size, 1), (size, sign)
                size += 1
        assert size == 512

        def add(row, x, v):
            i, w = labels[x]
            row[i] += w*v

        extra = [0]*size

        def value(x, v):
            add(extra, x, v)
            add(extra, None, -v)

        if sign == -1:
            value(0, self.params.minus_shift)
            for x in self.minus_roots:
                value(x, 1)
        else:
            for v, ids in [(1, self.plus_left), (-1, self.plus_right)]:
                for x in ids:
                    value(x, v)
                    value(self.J(x), v)
                    value(0, -v)

        def transfer(y):
            row = [0]*size
            for x, v in self.circles[y].items():
                add(row, x, S*v)
            add(row, self.bar(y), -(S**3+1))
            return row

        origin = transfer(None)
        rows = ResidueRows(size, p)
        rows.insert(extra)
        count = 1
        for y in range(Q):
            if len(rows.pivots) == size-1:
                break
            rows.insert([x-b for x, b in zip(transfer(y), origin, strict=True)])
            count += 1
        sol = rows.line()
        assert sum(a*b for a, b in zip(extra, sol, strict=True)) % p == 0
        vals = {x: sol[j]*w % p for x, (j, w) in labels.items()}
        v = {x: (z-vals[None]) % p for x, z in vals.items()}
        constant = None
        for y, row in self.circles.items():
            z = (S*sum(v[x]*c for x, c in row.items())-(S**3+1)*v[self.bar(y)]) % p
            if constant is None:
                constant = z
            assert z == constant
        print(f"sign={sign:+} modulus={p} rank=511/512 inspected={count}", flush=True)
        return [v[x] for x in range(Q)]

    def table(self):
        plus, minus = self.system(1), self.system(-1)
        F, zs = self.F, self.zs
        moduli = (prod(self.params.plus), prod(self.params.minus))
        M, L = F.order-1, self.params.modulus
        values = [crt((a, b), moduli) for a, b in zip(plus, minus, strict=True)]
        first = next(i for i, v in enumerate(values) if gcd(v, L) == 1)
        step = M//L
        B = F.power(self.alpha ^ zs[first], step*pow(values[first], -1, L))
        assert F.power(B, L) == 1
        assert all(F.power(B, L//p) != 1 for p in self.params.factors)
        assert all(F.power(self.alpha ^ x, step) == F.power(B, b)
                   for x, b in zip(zs, values, strict=True))
        self.base = B
        print(f"all {len(values)} labels verified, index={first} base={B}", flush=True)
        return values


def linear_table(basis):
    out = [0]
    for x in basis:
        out += [y ^ x for y in out]
    return out


def triangular_kernel(field, width, rows):
    """Eliminate one leading lane at a time, then backsolve all kernel vectors together."""
    block = Packed(field, width)
    mask, bits = block.mask, block.bits
    free, pivots = [], {}
    for i in range(width):
        idx = next((j for j, w in enumerate(rows) if w & mask), None)
        if idx is None:
            free.append(i)
            rows = [w >> bits for w in rows]
            continue
        v = rows[idx]
        rows[idx] = rows[-1]
        rows.pop()
        v = block.scale(v >> bits, field.inv(v & mask))
        pivots[i] = [block.at(v, j) for j in range(width-i-1)]
        table = block.axpy_table(v)
        rows = [(w >> bits) ^ block.product(table, w & mask) for w in rows]
    assert not any(rows)
    if not free:
        raise ArithmeticError("no interpolation pair")
    # Coordinate j is now packed across the kernel basis instead of across columns.
    b = Packed(field, len(free))
    sol = [0]*width
    for i, j in enumerate(free):
        sol[j] = 1 << (i*bits)
    for j in reversed(range(width)):
        if sol[j]:
            table = b.axpy_table(sol[j])
            for i, pivot in pivots.items():
                if i >= j:
                    break
                a = pivot[j-i-1]
                if a:
                    sol[i] ^= b.product(table, a)
    return b, sol


def low_taylor(b, coeffs, root):
    """Compute just orders 0 through 32 of the translated polynomials."""
    # Modulo X^64 one has (X+root)^h=root^h for a power of two h >= 64.
    h = 1 << (len(coeffs).bit_length()-1)
    while h >= 64:
        z = b.field.power(root, h)
        for i in range(len(coeffs)-h):
            if coeffs[i+h]:
                coeffs[i] ^= b.scale(coeffs[i+h], z)
        coeffs = coeffs[:h]
        h >>= 1
    return taylor(b, coeffs, root)[:S+1]


class FullGrid:
    """Use the first H+1 sample values of A as the interpolation unknowns."""

    def __init__(self, case):
        F, K, zs = case.F, case.K, case.zs
        self.F, self.zs, self.alpha = F, zs, case.alpha
        self.degree = D = case.params.degree
        self.bound = H = D*(S+1)//2
        self.binary_basis = [zs[1 << i] for i in range(10)]
        table = [linear_table([K.mul(a, 1 << i) for i in range(10)]) for a in range(Q)]
        self.bar = bar = [K.bar(a) for a in range(Q)]
        inv = [0]+[K.inv(i) for i in range(1, Q)]
        # N(T) = product_{j=0}^H (T+j). The nodes here are field codes.
        N = [1]
        for j in range(H+1):
            v = [table[j][x] for x in N]+[0]
            for i, x in enumerate(N):
                v[i+1] ^= x
            N = v
        self.L = []
        self.Lbar = []
        norms = []
        for j in range(H+1):
            # Synthetic division of N by T+j, then normalize to value one.
            d = [0]*(H+1)
            r = 0
            for i in range(H, -1, -1):
                r = d[i] = N[i+1] ^ table[j][r]
            assert N[0] == table[j][r]
            a = 0
            for x in reversed(d):
                a = table[j][a] ^ x
            assert a
            norms.append(inv[a])
            d = [table[inv[a]][x] for x in d]
            self.L.append(d)
            self.Lbar.append([bar[x] for x in d])
        self.extra = []
        for z in range(H+1, Q):
            v = 1
            for j in range(H+1):
                v = table[v][z ^ j]
            row = [table[table[v][norms[j]]][inv[z ^ j]] for j in range(H+1)]
            self.extra.append(row)
        fx = [F.power(self.alpha, Q**i) for i in range(D)]
        self.roots = [F.power(a, S) for a in fx]+fx

    def multiples(self, v):
        return linear_table([self.F.mul(v, a) for a in self.binary_basis])

    def coefficients(self, pack, weights, basis):
        v = [0]*(self.bound+1)
        for a, row in zip(weights, basis, strict=True):
            if a:
                table = pack.axpy_table(a)
                t = linear_table([pack.product(table, x) for x in self.binary_basis])
                for j, c in enumerate(row):
                    v[j] ^= t[c]
        return v

    def kernel(self, values):
        H = self.bound
        packed = Packed(self.F, H+1)
        scaled = [self.multiples(x) for x in values]
        rows = [packed.pack(scaled[j][self.bar[a]] ^ scaled[z][a] for j, a in enumerate(row))
                for z, row in enumerate(self.extra, H+1)]
        del scaled
        b, v = triangular_kernel(self.F, H+1, rows)
        d = self.coefficients(b, [b.scale(x, values[i]) for i, x in enumerate(v)], self.Lbar)
        a = self.coefficients(b, v, self.L)
        return b, d+a

    def short_lists(self, choices, shift, multiplier, ratio):
        """Build integer contributions and witness powers from independent positions."""
        F = self.F
        terms = []
        for j in range(shift):
            part = []
            for a in choices[j]:
                value = 0
                for i in range(j, self.degree, shift):
                    u = S+1-a if (i//shift) % 2 else a
                    if u not in choices[i]:
                        break
                    value += u << (10*i)
                else:
                    v = multiplier*value
                    part.append((v, F.power(ratio, v)))
            terms.append(part)

        def visit(start, value, power):
            if start == shift:
                yield value, power
            else:
                for a, z in terms[start]:
                    yield from visit(start+1, value+a, F.mul(power, z))

        yield from visit(0, 0, 1)

    def candidates(self, b, cols, step, shift, ratio, target):
        D, H = self.degree, self.bound
        choices = []
        for i, x in enumerate(self.roots):
            start = 0 if i < D else H+1
            jet = low_taylor(b, cols[start:start+H+1], x)
            obs = [j for j in b.increases(jet) if j]
            keep = [u for u in obs if all((j+1-u) % S <= D for j in obs)]
            if not keep or len(keep) > (2 if D == 16 else 4):
                raise ArithmeticError("invalid root orders")
            choices.append(keep)
        # Match the exact-division residue and the ratio simultaneously.
        highs = {}
        for a, z in self.short_lists(choices[:D], shift, S, ratio):
            highs.setdefault((a % step, z), []).append(a)
        for b0, z in self.short_lists(choices[D:], shift, 1, ratio):
            key = b0 % step, self.F.mul(target, z)
            for a in highs.get(key, ()):
                yield (a-b0)//step

    def recover(self, p, values, witness, shift):
        """Read one coordinate solely from the common-power samples."""
        F = self.F
        if len(values) != Q or any(not 0 < a < F.order for a in values):
            raise ArithmeticError("missing or invalid sample")
        if all(v == values[0] for v in values):
            return 0, values[0], 0
        step = (F.order-1)//p
        b, cols = self.kernel(values)
        i, j = witness
        ratio = F.div(self.alpha ^ self.zs[i], self.alpha ^ self.zs[j])
        target = F.div(values[i], values[j])
        for x in self.candidates(b, cols, step, shift, ratio, target):
            if 0 < x < p:
                scalar = F.div(values[j], F.power(self.alpha ^ self.zs[j], step*x))
                return x, scalar, b.width
        raise ArithmeticError("no coordinate matches the witness ratio")


def verify_answer(F, g, h, result, factors):
    """Check exact order, minimality or a nonmembership witness by ordinary field powers."""
    M = F.order-1
    e, x = result.order, result.exponent
    assert 0 < e <= M and M % e == 0
    assert F.power(g, e) == 1
    assert all(e % p or F.power(g, e//p) != 1 for p in factors)
    if x is None:
        assert F.power(h, e) != 1
    else:
        assert 0 <= x < e and F.power(g, x) == h


def check_answers(case, table, pair):
    F = case.F
    start = monotonic()
    M, L = F.order-1, case.params.modulus
    decoder = FullGrid(case)
    factors = case.params.factors + tuple(p for p, _ in case.small)
    # This second implementation uses bit-by-bit products instead of four-bit windows.
    check = Binary(F.modulus)
    if pair:
        targets = list(dict.fromkeys(pair))
        pairs = [tuple(pair)]
    else:
        assert all(check.power(2, M//p) != 1 for p in factors)
        targets = [2, 3, F.power(2, L), F.power(2, 3*L),
                   F.power(2, M//25), F.power(2, M//5), 1]
        assert len(set(targets)) == len(targets)
        pairs = list(product(targets, repeat=2))
    detail = {}
    for shift, group in case.params.groups().items():
        p = prod(group)
        assert pow(S, 2*shift, p) == p-1
        i = next(i for i, b in enumerate(table) if gcd(b-table[0], p) == 1)
        ratio = F.div(case.alpha ^ case.zs[i], case.alpha ^ case.zs[0])
        witness = F.power(ratio, M//p)
        assert F.power(witness, p) == 1
        assert all(F.power(witness, p//r) != 1 for r in group)
        detail[p] = shift, (i, 0)
    coords = {}
    for w in targets:
        values = []
        dims = []
        for p, (shift, witness) in detail.items():
            y = F.power(w, M//p)
            row = [F.power(y, a % p) for a in table] if y != 1 else [1]*Q
            c, scalar, dim = decoder.recover(p, row, witness, shift)
            # Certify the coordinate against the independently verified common base.
            assert scalar == 1 and F.power(case.base, (L//p)*c) == y
            values.append(c)
            dims.append(dim)
        coords[w] = crt(values, list(detail))
        print(f"element={w} kernel dimensions={dims} elapsed={monotonic()-start:.2f} s",
              flush=True)
    counts = Counter()
    for g, h in pairs:
        result = combine_components(F, g, h, case.small, L, coords[g], coords[h])
        verify_answer(check, g, h, result, factors)
        x = result.exponent
        counts["outside" if x is None else "member"] += 1
        if pair or (g, h) in [(2, 3), (3, 2), (targets[4], targets[5]), (targets[5], targets[4])]:
            detail_text = (f"nonmember h^order={check.power(h, result.order)}"
                           if x is None else f"least exponent={x}")
            print(f"base={g} target={h} order={result.order} {detail_text}", flush=True)
    if not pair:
        assert counts["member"] and counts["outside"]
        print(f"all {len(pairs)} ordered pairs verified {dict(counts)}", flush=True)


def main(params, description):
    if not __debug__:
        raise RuntimeError("assertions are required")
    parser = argparse.ArgumentParser(description=description)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--tables-only", action="store_true", help="stop after table verification")
    group.add_argument("--pair", nargs=2, type=lambda x: int(x, 0), metavar=("G", "H"),
                       help="solve G^x=H in polynomial-basis encoding, decimal or 0x...")
    args = parser.parse_args()
    M = (1 << params.bits)-1
    if args.pair and not all(1 <= x <= M for x in args.pair):
        parser.error(f"both field elements must be in [1,2^{params.bits}-1]")
    t = monotonic()
    case = Presentation(params)
    print(f"fields and identities checked in {monotonic()-t:.2f} s", flush=True)
    table = case.table()
    print(f"table complete in {monotonic()-t:.2f} s", flush=True)
    if not args.tables_only:
        check_answers(case, table, args.pair)
        print(f"complete in {monotonic()-t:.2f} s", flush=True)
