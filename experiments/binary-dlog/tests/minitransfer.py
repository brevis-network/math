"""Small transfer and complete binary logarithm checks at 40, 56 and 64 bits.

Run from the repository root with python3 -BS tests/minitransfer.py.
Only Python's standard library and source modules in reference/ are used.
All inputs are constructed here. No previously computed labels are read.
"""

import argparse
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import sys
from time import monotonic

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reference.binary import Binary, Polynomials, Quadratic, embed_root, evaluate_binary
from reference.curves import Curve, Quotient, neg
from reference.filtered import powers, taylor, transpose
from reference.packed import Packed
from reference.sections import roots
from reference.solve import combine_components, strip_primes


# For each n, E over GF(16) has exactly n/4 points and a generator.
CURVES = {40: (8, 6), 56: (8, 8), 64: (0, 1)}
S, Q = 16, 256


class PrimeRows:
    """Incremental echelon form, used only for these verified prime moduli."""

    def __init__(self, width, p):
        if p <= Q or any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            raise ValueError("expected a prime exceeding 256")
        self.width, self.p = width, p
        self.pivots = {}

    def insert(self, row):
        p = self.p
        row = [v % p for v in row]
        for i, a in enumerate(row):
            if not a:
                continue
            if i not in self.pivots:
                r = pow(a, -1, p)
                self.pivots[i] = [x*r % p for x in row[i:]]
                return True
            row[i:] = [(x-a*y) % p for x, y in zip(row[i:], self.pivots[i], strict=True)]
        return False

    @property
    def nullity(self):
        return self.width - len(self.pivots)

    def line(self):
        if self.nullity != 1:
            raise ArithmeticError("the kernel is not a line")
        v = [0]*self.width
        for i in reversed(range(self.width)):
            if i not in self.pivots:
                v[i] = 1
            else:
                v[i] = -sum(x*y for x, y in zip(self.pivots[i], v[i:], strict=True)) % self.p
        return v


class SmallProducts:
    """Cache the 256-by-256 multiplication table only for factoring small polynomials."""

    def __init__(self, K):
        self.inv = K.inv
        self.values = [[K.mul(i, j) for j in range(Q)] for i in range(Q)]

    def mul(self, a, b):
        return self.values[a][b]


def split_factors(poly, g):
    """Return the roots with multiplicities if g splits up to a nonzero constant."""
    if not g:
        return None
    rem = g
    factors = []
    for x in range(Q):
        while len(rem) > 1 and not poly.evaluate(rem, x):
            rem, r = poly.divrem(rem, [x, 1])
            assert not r
            factors.append(x)
        if len(rem) == 1:
            return factors
    return None


def extra_relations(K, f):
    """Divide f by G and accept a relation only if both quotient and remainder split."""
    poly = Polynomials(SmallProducts(K))
    k = (len(f) - 2)//2
    for a in range(Q):
        base = [1]
        for _ in range(k):
            base = poly.mul(base, [a, 1])
        for b in range(Q):
            G = poly.mul(base, [b, 1])
            H, R = poly.divrem(f, G)
            factors = split_factors(poly, H)
            if factors is None:
                continue
            right = split_factors(poly, R)
            if right is not None:
                assert poly.add(poly.mul(G, H), R) == f
                yield [a]*k + [b] + factors, right


class Presentation:
    """A degree-2d Lang orbit over GF(16), with coefficients lifted to GF(256)."""

    def __init__(self, n):
        self.n = n
        self.d = d = n//8
        self.F, self.k = F, k = Binary.first(n), Binary(0b10011)
        self.K = K = Quadratic(k)
        A, B = CURVES[n]
        E = Curve(k, A, B)
        points = list(E.points())
        assert len(points) == 2*d
        initial = next(U for U in points if E.exact_order(U, 2*d))
        qu = Quotient(E, initial, 2*d)
        root = embed_root(k.modulus, F)
        small = [evaluate_binary(x, root, F) for x in range(S)]
        w = F.artin_schreier(small[K.trace_one])
        assert w is not None
        self.zs = zs = [small[x % S] ^ F.mul(small[x//S], w) for x in range(Q)]
        back = {z: i for i, z in enumerate(zs)}
        assert len(back) == Q and all(F.power(z, Q) == z for z in zs)

        # Recover the actual shift for the chosen root. It need not equal initial.
        poly = Polynomials(F)
        self.alpha = alpha = poly.root_of_split([small[x] for x in qu.J.f])
        curve = Curve(F, small[A], small[B])
        P = next(curve.fiber(alpha))
        sigma = tuple(F.power(x, S) for x in P)
        delta = curve.add(sigma, neg(P))
        self.R = R = tuple(back[x] for x in delta)
        assert max(R) < S and E.contains(R) and E.exact_order(R, 2*d)
        assert len({F.power(alpha, S**i) for i in range(2*d)}) == 2*d

        f = [1]
        for i in range(d):
            f = poly.mul(f, [F.power(alpha, Q**i), 1])
        self.f = [back[v] for v in f]
        assert poly.evaluate([zs[v] for v in self.f], alpha) == 0
        self.C = k.sqrt(B)
        assert F.mul(alpha, F.power(alpha, S**d)) == small[self.C]
        a, b = R[0], E.add(R, R)[0]
        h = k.mul(a, b)
        self.circles = {}
        for y in [None, *range(Q)]:
            if y is None:
                form = (1, 0, h)
            else:
                z = K.norm(y)
                form = (z ^ h, K.mul(a, K.mul(a, K.bar(y)) ^ K.mul(b, y)), B ^ K.mul(h, z))
            self.circles[y] = dict(roots(K, form))
            assert sum(self.circles[y].values()) == S+1
        self._check_identity(small, a, b, B)
        self.small, self.large = strip_primes(F.order-1, 2*Q)
        factors, remainder = strip_primes(self.large, self.large)
        assert remainder == 1 and all(p == v for p, v in factors)
        self.primes = tuple(p for p, v in factors)
        assert prod(self.primes) == self.large

    def _check_identity(self, small, a, b, B):
        """Check all translated products directly at alpha, including the poles at infinity."""
        F, K, x = self.F, self.K, self.alpha
        m = F.mul
        z = F.power(x, S)
        xm, xp = F.power(x, S**(2*self.d-1)), F.power(x, Q)
        v = m(x, z)
        H = v ^ small[self.k.mul(a, b)]
        assert H
        for y, row in self.circles.items():
            lhs = 1
            for t, mult in row.items():
                if t is not None:
                    lhs = m(lhs, F.power(x ^ self.zs[t], mult))
            rhs = H
            if y is not None:
                rhs = m(rhs, m(xm ^ self.zs[y], xp ^ self.zs[K.bar(y)]))
            # Removing the leading coefficient changes the product by a K-unit.
            assert lhs and rhs and F.power(F.div(lhs, rhs), Q-1) == 1

    def bar(self, x):
        return None if x is None else self.K.bar(x)

    def involution(self, x):
        y = 0 if x is None else None if x == 0 else self.K.div(self.C, x)
        return self.bar(y) if self.d % 2 else y

    def table(self, p):
        """The unknowns are signed orbit values, with the additive constant removed."""
        sign = pow(S, self.d, p)
        assert sign in (1, p-1)
        sign = 1 if sign == 1 else -1
        labels = {}
        size = 0
        for x in self.circles:
            if x in labels:
                continue
            y = self.involution(x)
            assert self.involution(y) == x
            if (x == y and sign < 0) or (x is None and sign > 0):
                labels[x] = labels[y] = (0, 0)
            else:
                labels[x], labels[y] = (size, 1), (size, sign)
                size += 1

        def add(row, x, value):
            i, w = labels[x]
            row[i] += value*w

        system = PrimeRows(size, p)
        equations = []
        for y, row in self.circles.items():
            data = [0]*size
            for x, v in row.items():
                add(data, x, S*v)
            add(data, self.bar(y), -(S**3+1))
            equations.append(data)
        first = equations[0]
        constraints = [[a-b for a, b in zip(row, first, strict=True)] for row in equations[1:]]
        for row in constraints:
            system.insert(row)
        initial = system.nullity
        selected = []
        for left, right in extra_relations(self.K, self.f):
            row = [0]*size
            for x in left:
                add(row, x, 1)
            for x in right:
                add(row, x, -1)
            add(row, None, len(right)-len(left))
            if system.insert(row):
                constraints.append(row)
                selected.append((left, right))
            if system.nullity == 1:
                break
        coeff = system.line()
        assert all(sum(a*b for a, b in zip(row, coeff, strict=True)) % p == 0
                   for row in constraints)
        vals = {x: coeff[j]*w % p for x, (j, w) in labels.items()}
        logs = [(vals[x]-vals[None]) % p for x in range(Q)]
        assert initial == len(selected) + 1

        # This check happens only after solving. It certifies all label ratios.
        F = self.F
        step = (F.order-1)//p
        pivot = next(i for i, a in enumerate(logs) if a)
        base = F.power(self.alpha ^ self.zs[pivot], step*pow(logs[pivot], -1, p))
        assert base != 1 and F.power(base, p) == 1
        assert all(F.power(self.alpha ^ z, step) == F.power(base, b)
                   for z, b in zip(self.zs, logs, strict=True))
        print(f"  p={p}  columns={size}  nullities={initial}->1  "
              f"split relations={len(selected)}  checked labels={len(logs)}", flush=True)
        return logs, selected


def crt(values, primes):
    x, mod = 0, 1
    for value, p in zip(values, primes, strict=True):
        x += mod*((value-x)*pow(mod, -1, p) % p)
        mod *= p
    return x


class FullGrid:
    """A common-power decoder using every element of GF(256), including zero."""

    def __init__(self, case):
        F, d = case.F, case.d
        self.F, self.d, self.zs = F, d, case.zs
        self.alpha = case.alpha
        self.budgets = (68,) if d == 8 else tuple(17*i for i in range(1, d//2+1))
        self.degree = D = self.budgets[-1]
        self.packed = P = Packed(F, 2*(D+1))
        self.rows = []
        for z in case.zs:
            left = P.pack(powers(F, F.power(z, S), D))
            right = P.pack(powers(F, z, D)) << ((D+1)*F.bits)
            self.rows.append((left, right))
        fx = [F.power(case.alpha, Q**i) for i in range(d)]
        self.roots = [F.power(x, S) for x in fx] + fx
        self.projected = {}
        for p in case.primes:
            # Opposite positions complement each other in base 16.
            offset = 4 if p == 65537 else d
            assert pow(S, offset, p) == p-1
            step = (F.order-1)//p
            assert step % (Q-1) == 0
            self.projected[p] = tuple(F.power(case.alpha ^ z, step) for z in case.zs)

    def digits(self, kernel):
        """List the exponent digits compatible with the common degree budgets."""
        p, D, d = self.packed, self.degree, self.d
        if not kernel:
            return
        # The degree filtration selects a basis for each of the nested budgets.
        basis = list(p.degree_basis(kernel, D+1))
        b, columns = transpose(p, [v for _, _, v in basis])
        jets = []
        for i, root in enumerate(self.roots):
            start = 0 if i < d else D+1
            jets.append(taylor(b, columns[start:start+D+1], root)[:S+1])
        for H in self.budgets:
            mask = b.pack(b.mask if max(u, v) <= H else 0 for u, v, _ in basis)
            if not mask:
                continue
            candidates = []
            for jet in jets:
                orders = [j for j in b.increases(row & mask for row in jet) if j]
                keep = [c for c in orders if all((j+1-c) % S <= d for j in orders)]
                assert len(keep) <= 2
                if not keep:
                    break
                candidates.append(keep)
            if len(candidates) != 2*d:
                continue
            highs = [v for v in product(*candidates[:d]) if sum(v) == H]
            lows = [v for v in product(*candidates[d:]) if sum(v) == H]
            for a, b0 in product(highs, lows):
                yield sum((S*a[i]-b0[i]) << (8*i) for i in range(d))

    def recover(self, p, values):
        """Recover c and the multiplier in values[z] = lambda*(alpha+z)^(step*c)."""
        F, pack = self.F, self.packed
        if len(values) != Q or any(not 0 < x < F.order for x in values):
            raise ValueError("expected 256 nonzero samples")
        if all(y == values[0] for y in values):
            return 0, values[0]
        step = (F.order-1)//p
        powers_p = self.projected[p]
        j = next(j for j, a in enumerate(powers_p) if a != powers_p[0])
        ratio = F.div(powers_p[j], powers_p[0])
        target = F.div(values[j], values[0])
        for sign in ((1,) if self.d == 8 else (1, -1)):
            rows = [(a ^ pack.scale(b, y)) if sign > 0 else (pack.scale(a, y) ^ b)
                    for (a, b), y in zip(self.rows, values, strict=True)]
            basis = pack.kernel(rows)
            for x in self.digits(basis):
                c, r = divmod(x, step)
                if r or not 0 < c < p:
                    continue
                c = sign*c % p
                if F.power(ratio, c) != target:
                    continue
                scalar = F.div(values[0], F.power(powers_p[0], c))
                if any(F.mul(scalar, F.power(z, c)) != y
                       for z, y in zip(powers_p, values, strict=True)):
                    raise ArithmeticError("the samples do not have a common exponent")
                return c, scalar
        raise ArithmeticError("no exponent matches the table")


def check_answers(case, tables):
    F, primes = case.F, case.primes
    M = F.order - 1
    factors = [p for p, _ in case.small] + list(primes)
    # The generator is for verification only. No labels depend on it.
    g = next(a for a in range(2, F.order) if all(F.power(a, M//p) != 1 for p in factors))
    targets = list(dict.fromkeys([g, 2, 3, 0x84001, 0xD0352178E9, 0x14D,
                                  0x11A7, 1, F.power(g, 123456789),
                                  F.power(g, case.large), F.power(g, M//case.large),
                                  F.power(g, M-1), F.power(g, M//3)]
                                 + [F.power(g, p) for p in primes]))
    decoder = FullGrid(case)
    coordinates = []
    for j, w in enumerate(targets):
        residues = []
        for p in primes:
            y = F.power(w, (M//p))
            # Exercise the unknown multiplier, including for constant samples.
            scalar = F.power(g, j+1)
            values = [F.mul(scalar, F.power(y, a)) for a in tables[p]]
            c, factor = decoder.recover(p, values)
            assert factor == scalar
            residues.append(c)
        coordinates.append(crt(residues, primes))
    assert gcd(coordinates[0], case.large) == 1
    answers = [[combine_components(F, a, b, case.small, case.large, x, y)
                for b, y in zip(targets, coordinates, strict=True)]
               for a, x in zip(targets, coordinates, strict=True)]
    logs = [v.exponent for v in answers[0]]
    assert logs[0] == 1
    assert all(F.power(g, a) == w for a, w in zip(logs, targets, strict=True))
    counts = Counter()
    for i, j in product(range(len(targets)), repeat=2):
        answer = answers[i][j]
        r = gcd(logs[i], M)
        order = M//r
        want = None if logs[j] % r else (0 if order == 1 else
                logs[j]//r * pow(logs[i]//r, -1, order) % order)
        assert (answer.exponent, answer.order) == (want, order)
        assert answer.check_powers(F, targets[i], targets[j])
        counts["member" if want is not None else "outside"] += 1
    assert counts["member"] and counts["outside"]
    print(f"  base={g}  targets={targets}", flush=True)
    print(f"  logs={logs}  pairs={dict(counts)}", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, choices=sorted(CURVES))
    parser.add_argument("--tables-only", action="store_true")
    args = parser.parse_args()
    for n in ([args.n] if args.n else CURVES):
        start = monotonic()
        case = Presentation(n)
        print(f"n={n}  modulus={case.F.modulus}  shift={case.R}  f={case.f}", flush=True)
        tables = {}
        for p in case.primes:
            tables[p], relations = case.table(p)
            print("    factors", relations, flush=True)
        if not args.tables_only:
            check_answers(case, tables)
        print(f"  verified in {monotonic()-start:.2f} s", flush=True)


if __name__ == "__main__":
    main()
