"""One modular evaluation per auxiliary prime in a finite field DLP.

Inputs use the polynomial basis of extension.py. A constant coefficient
shift by a multiple of Q ensures sufficiently many modular linear factors.
The full integer remainder vector is recovered by LLL and nearest-plane
rounding. This variant stores the full CRT modulus.
"""

from dataclasses import dataclass, replace
from math import isqrt

from flint import fmpq, fmpq_mat

from ball import ball_size
from digit_arithmetic import prefix_boxes, trial_prime
from dlog import ceil_log2
from extension import at_point, eval_mod, limits
from extension_pair import ExtensionPair
from paired import even_digits
from theta_lattice import _lll, dot, minus_multiple, nearest, orthogonalize


@dataclass(frozen=True)
class Plan:
    rule: tuple
    bits: int
    places: tuple
    cap: int
    shift: int


def threshold(rule, bits):
    """A sufficient lower bound for sum floor(log2 r), strictly above
    the binary logarithm of the determinant bound for lattice separation.
    """
    m = len(rule)
    return 1+(m-1)*ceil_log2(1+sum(rule))+m*(ceil_log2(m)+m+bits)


def candidates(q, rule, bases, cap, usable):
    """All constant shifts with a root, once per residue class per prime.

    For a given t, the only possible shift b modulo r is F_0(t)/q. Mark
    the first valid root of each class. Repeating one class never earns
    extra bits. The returned list holds a certified lower bound per shift.
    """
    credits = [0]*cap
    m = len(rule)
    for r in usable:
        inv = pow(q, -1, r)
        classes = bytearray(r)
        weight = r.bit_length()-1
        for t in range(r):
            b = (pow(t, m, r)-eval_mod(rule, t, r))*inv % r
            if classes[b] or any(not eval_mod(u, t, r) for u in bases):
                continue
            classes[b] = 1
            for j in range(b, cap, r):
                credits[j] += weight
    return credits


def collect(rule, bases, usable, goal, stats):
    """Return the first acceptable root per prime until goal bits."""
    points = []
    for r in usable:
        for t in range(r):
            if pow(t, len(rule), r) != eval_mod(rule, t, r):
                continue
            if all(eval_mod(u, t, r) for u in bases):
                points.append((r, t))
                goal -= r.bit_length()-1
                break
            stats["excluded_roots"] += 1
        if goal <= 0:
            return tuple(points)
    return ()


def plan(p, q, rule, data, boxes, stats, *, first_cap=16):
    """An exhaustive search. A growing cap avoids any asymptotic cutoff."""
    if first_cap < 2 or q != p**len(rule):
        raise ValueError("inconsistent cap or field size")
    bases, cap = data.bases(), first_cap
    _, initial = limits(data, boxes, rule)
    while True:
        primes = tuple(r for r in range(3, cap+1, 2) if r != p and trial_prime(r))
        floor = threshold(rule, initial)
        if sum(r.bit_length()-1 for r in primes) >= floor:
            points = collect(rule, bases, primes, floor, stats)
            if points:
                stats["max_cap"] = max(stats["max_cap"], cap)
                return Plan(rule, initial, points, cap, 0)
            scores = candidates(q, rule, bases, cap, primes)
            for b in range(1, cap):
                if scores[b] < floor:
                    continue
                shifted = (rule[0]+b*q,) + rule[1:]
                _, bits = limits(data, boxes, shifted)
                need = threshold(shifted, bits)
                if scores[b] >= need:
                    points = collect(shifted, bases, primes, need, stats)
                    if not points:
                        raise ArithmeticError("root count did not match the second scan")
                    stats["shifted"] += 1
                    stats["max_cap"] = max(stats["max_cap"], cap)
                    return Plan(shifted, bits, points, cap, b)
        cap *= 2


def combine(x, product, y, r):
    """CRT of x modulo product with y modulo a new prime r."""
    return x + product*((y-x)*pow(product, -1, r) % r)


def decode(m, modulus, point, value, bits):
    """Find the short representative of the indicated evaluation class."""
    if not (m > 0 and modulus > 1 and bits >= 0
            and 0 <= point < modulus and 0 <= value < modulus):
        raise ValueError("invalid evaluation constraint")
    rows = [(fmpq(modulus),)+(fmpq(0),)*(m-1)]
    for i in range(1, m):
        row = tuple(fmpq(int(j == i)) for j in range(1, m))
        rows.append((fmpq(-pow(point, i, modulus)),)+row)
    basis = _lll(tuple(rows))
    if abs(fmpq_mat(basis).det()) != modulus:
        raise ArithmeticError("wrong lattice determinant")
    for row in basis:
        if not all(x.q == 1 for x in row) or eval_mod(tuple(map(int, row)), point, modulus):
            raise ArithmeticError("wrong lattice vector")
    orth, sq, _ = orthogonalize(basis)
    if min(sq) <= 4 << (2*bits):
        raise ArithmeticError("insufficient separation for unique rounding")
    y = (fmpq(value),)+(fmpq(0),)*(m-1)
    for a, v, n in reversed(tuple(zip(basis, orth, sq, strict=True))):
        y = minus_multiple(y, nearest(dot(y, v)/n), a)
    if any(x.q != 1 or x < 0 for x in y) or sum(y) > (1 << bits):
        raise ArithmeticError("invalid integer remainder height")
    result = tuple(map(int, y))
    if eval_mod(result, point, modulus) != value:
        raise ArithmeticError("reconstructed residue mismatch")
    return result


def recover(schedule, data, scalar, stats):
    """Scalar uses the usual frequency computation with coefficients in F_r."""
    product, point, value = 1, 0, 0
    for r, t in schedule.places:
        v = scalar(at_point(data, t, r), r)
        point = combine(point, product, t, r)
        value = combine(value, product, v, r)
        product *= r
        stats["root_evaluations"] += 1
    stats["max_crt_bits"] = max(stats["max_crt_bits"], product.bit_length())
    stats["decodes"] += 1
    return decode(len(schedule.rule), product, point, value, schedule.bits)


class RootLog(ExtensionPair):
    """Paired solver with root evaluations instead of interpolation."""

    def __init__(self, p, rule, g, h, *, integer=False):
        super().__init__(p, rule, g, h, integer=integer)
        if self.q >= 4:
            d = 2 if self.q == 4 else min(even_digits(self.n), self.n-self.n % 2)
            self.shape = replace(self.shape, digits=d)
            self.shape.check(self.q)
            self.by = 1 << ((self.n+d-1)//d)
            self.boxes = tuple(prefix_boxes(self.q-1, self.by, d))

    def projection(self, center, k, N, h):
        W = isqrt(N)
        data = self.data(center, k, W, h)
        enclosing = tuple(((0, 2*W+1),)*k + box for box in self.boxes)
        schedule = plan(self.p, self.q, self.rule, data, enclosing, self.stats)

        def scalar(point, r):
            return self.prime_residue(point, N, W, r)

        coeffs = recover(schedule, data, scalar, self.stats)
        return schedule, coeffs

    def query(self, center, k, N, h):
        if not (0 <= k <= self.shape.a and 0 <= N <= self.shape.budget):
            raise ValueError("query outside the promised ball")
        self.stats["queries"] += 1
        if not k or not N:
            return int(self.g_power(center) == h)
        _, coeffs = self.projection(center, k, N, h)
        value = -coeffs[0] % self.q
        if any(x % self.q for x in coeffs[1:]) or value > ball_size(k, N):
            raise ArithmeticError("invalid lifted count")
        self.trace.append((center, k, N, h, value))
        return value


if __name__ == "__main__":
    for g, h in [((0, 1), (1, 1)), ((1, 0), (0, 1))]:
        solver = RootLog(2, (1, 1), g, h)
        print("field", solver.q, "g", g, "h", h, "least", solver.solve())
        print(solver.trace)
        print(dict(sorted(solver.stats.items())))
