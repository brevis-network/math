"""Asymmetric prime-field discrete logarithms by integer balls and interpolation.

The default evaluator converts rigorous Acb enclosures to dyadic numbers.
All interpolation and modular reconstruction are exact. --integer uses
only fixed-point elementary functions for the analytic steps. Even for
small inputs the uniform precision schedule is intentionally conservative.

Examples
    python3 ball.py 7 2 4 --trace
    python3 ball.py 7 2 3 --trace
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from flint import acb, arb, ctx, fmpq as Q

from digit_arithmetic import Lift, prefix_boxes, trial_prime
from dlog import (Precision, ceil_log2, moduli, negative_transform,
                  positive_log_table, sparse_levels, windows)
from duplication import theta_fixed, theta_interval
from dyadic import gaussian_fixed, round_ratio, rounded_shift, unit_fixed
from theta_lattice import dot, fractional


def ceil_sqrt_ratio(x, y):
    return 1+isqrt((x-1)//y)


def filter_digits(n):
    return min(n, ceil_sqrt_ratio(2*n, max(1, ceil_log2(n))))


@lru_cache(maxsize=128)
def ball_size(k, budget):
    """Count lattice points by grouping the squared lengths, not the points."""
    if k < 0 or budget < 0:
        raise ValueError("negative dimension or radius budget")
    v = [1] * (budget+1)
    for _ in range(k):
        new = v[:]
        for q in range(1, isqrt(budget)+1):
            start = q*q
            for j in range(start, budget+1):
                new[j] += 2*v[j-start]
        v = new
    return v[-1]


@dataclass(frozen=True)
class Shape:
    a: int
    base: int
    digits: int

    @property
    def budget(self):
        # Ordinary digits are in [0,base-1]. The proof permits a*base**2.
        return self.a*(self.base-1)**2

    @classmethod
    def default(cls, p):
        if p < 5:
            raise ValueError("the fields of orders 2 and 3 are handled directly")
        n = ceil_log2(p)
        a = ceil_sqrt_ratio(n, 1)
        exponent = (n-2)//a - 6
        if exponent > 0:
            return cls(a, 1 << exponent, filter_digits(n))
        # A finite small-input variant. At rank one B=2 gives three points.
        while ball_size(a, a) >= p:
            a -= 1
        return cls(a, 2, filter_digits(n))

    def check(self, p):
        if (self.a < 1 or self.base < 2 or not 1 <= self.digits <= ceil_log2(p)
                or ball_size(self.a, self.budget) >= p):
            raise ValueError("the entire ball must have fewer than p elements")


@dataclass(frozen=True)
class SamplePlan:
    start: int
    precision: int

    @classmethod
    def make(cls, N, b):
        start = ceil_sqrt_ratio(2*N+3+45*b+2*b*N, 3)
        return cls(start, 8*(N+1)*(start+N)**2+4*N+42*b+6)


def nearest_dyadic(v, bits):
    """Round an Arb midpoint and require its whole interval to certify the result."""
    if not v.is_finite():
        raise ArithmeticError("nonfinite interval")
    a, e = v.mid().man_exp()
    value = rounded_shift(int(a), -int(e)-bits)
    if not abs(v-Q(value, 1 << bits)) < Q(1, 1 << bits):
        raise ArithmeticError("insufficient interval precision for dyadic conversion")
    return value


@lru_cache(maxsize=512)
def sample_nodes(N, b, integer):
    plan = SamplePlan.make(N, b)
    bits = plan.precision+4
    nodes = []
    for j in range(N+1):
        t2 = (plan.start+j)**2
        if integer:
            z = gaussian_fixed(Q(t2), bits)
        else:
            try:
                with ctx.workprec(bits+48):
                    z = nearest_dyadic((-arb.pi()*t2).exp(), bits)
            except ArithmeticError:
                z = gaussian_fixed(Q(t2), bits)
        nodes.append(Q(z, 1 << bits))
    if not 0 < nodes[-1] or not nodes[0] < 1:
        raise ArithmeticError("interpolation nodes out of range")
    weights = []
    for i, x in enumerate(nodes):
        weight = Q(1)
        for j, y in enumerate(nodes):
            if i != j:
                weight *= (1-y)/(x-y)
        weights.append(weight)
    return tuple(nodes), tuple(weights)


def positional_basis(matrix, scale, widths):
    """First Poisson transform with x-width 1/scale and arbitrary y-widths."""
    k, d = len(matrix), len(widths)
    rows = []
    for i, row in enumerate(matrix):
        rows.append(tuple(Q(scale*int(i == j)) for j in range(k))
                    + tuple(-w*u for w, u in zip(widths, row, strict=True)))
    for j in range(d):
        rows.append((Q(0),)*k + tuple(w*int(j == l) for l, w in enumerate(widths)))
    return tuple(rows)


def sample_terms(matrix, linear, box, scale, params, use_gaussians):
    """Generate components of f(q) from one fixed y-window at every node."""
    k = len(matrix)
    if not use_gaussians and all(hi-lo <= params.first for lo, hi in box):
        # Polynomially short coordinates can be retained exactly. The
        # number of such tuples is at most O(log n)**d for this branch.
        basis = positional_basis(((),)*k, scale, ())
        for y in product(*(range(lo, hi) for lo, hi in box)):
            xi = tuple(fractional(dot(row, y))/scale for row in matrix)
            yield Q(1), basis, (Q(0),)*k, xi, fractional(dot(linear, y))
        return

    for levels in sparse_levels(box, params):
        axes = (windows(lo, hi, j, params) for (lo, hi), j in zip(box, levels))
        for terms in product(*axes):
            centers, widths, weights = zip(*terms)
            prefactor = prod(widths)*prod(weights)
            if not prefactor:
                continue
            basis = positional_basis(matrix, scale, widths)
            c = (Q(0),)*k + tuple(-x*y for x, y in zip(widths, linear))
            xi = (Q(0),)*k + tuple(-x/y for x, y in zip(centers, widths))
            yield prefactor, basis, c, xi, Q(0)


def theta_component(basis, shift, xi, extra, bits, integer):
    """Return the two dyadic numerators after an optional character rotation."""
    if integer:
        if not extra:
            return theta_fixed(basis, shift, xi, bits)
        # The extra factor occurs only on the exact short y branch. Here
        # the lattice is scale*Z^k and its mass is at most 2^k.
        work = bits+len(shift)+8
        a, b = theta_fixed(basis, shift, xi, work)
        c, d = unit_fixed(extra, work)
        return (rounded_shift(a*c-b*d, 2*work-bits),
                rounded_shift(a*d+b*c, 2*work-bits))
    try:
        with ctx.workprec(bits+len(shift)+64):
            value = theta_interval(basis, shift, xi, bits+10)
            if extra:
                value *= acb(2*extra).exp_pi_i()
            return nearest_dyadic(value.real, bits), nearest_dyadic(value.imag, bits)
    except ArithmeticError:
        # This second evaluation uses only the proved, fixed bit schedule.
        return theta_component(basis, shift, xi, extra, bits, True)


def sample_value(matrix, linear, box, scale, params, precision, integer, use_gaussians, stats):
    bits = precision+8*params.lam+8
    real = imag = Q(0)
    for factor, basis, shift, xi, extra in sample_terms(
            matrix, linear, box, scale, params, use_gaussians):
        a, b = theta_component(basis, shift, xi, extra, bits, integer)
        real += factor*a
        imag += factor*b
        stats["theta"] += 1
        if len(shift) > len(matrix):
            stats["transformed"] += 1
    stats["nodes"] += 1
    stats["largest_precision"] = max(stats["largest_precision"], bits)

    def convert(t):
        shift_bits = bits-precision-4
        v = round_ratio(int(t.p), int(t.q) << shift_bits)
        return Q(v, 1 << (precision+4))
    return convert(real), convert(imag)


def ball_frequency(matrix, linear, box, N, b, stats, *, integer=False, use_gaussians=False):
    """Sum the bilinear character over ||x||^2 <= N and y in the box.

    The result is a dyadic numerator pair with denominator 2**(24*b+2).
    """
    plan = SamplePlan.make(N, b)
    params = Precision(b, len(linear))
    _, weights = sample_nodes(N, b, integer)
    real = imag = Q(0)
    for j, weight in enumerate(weights):
        a, c = sample_value(matrix, linear, box, plan.start+j, params,
                            plan.precision, integer, use_gaussians, stats)
        real += weight*a
        imag += weight*c
    stats["frequencies"] += 1
    return tuple(round_ratio(int(t.p) << (24*b+2), int(t.q)) for t in (real, imag))


def shifted_lift(p, g, h, shape, by, center, k, W):
    """Move all signed coordinates by W and absorb the offset modulo p."""
    weights = tuple(shape.base**j for j in range(k))
    powers = tuple(by**j for j in range(shape.digits))
    offset = pow(g, center-W*sum(weights), p) * pow(h, -1, p) % p
    return Lift(tuple(tuple(pow(g, x*y, p) for y in powers) for x in weights),
                tuple(pow(offset, y, p) for y in powers))


def lift_height(lift, N, W, boxes):
    """An integer height bound using Cauchy-Schwarz at each y corner."""
    k = len(lift.u)
    count = ball_size(k, N) * sum(prod(r-l for l, r in box) for box in boxes)
    peak = 0
    for box in boxes:
        y = tuple(r-1 for l, r in box)
        a = tuple(sum(j*ceil_log2(u) for j, u in zip(y, row)) for row in lift.u)
        bound = sum(j*ceil_log2(v) for j, v in zip(y, lift.v))
        bound += W*sum(a) + isqrt(N*sum(t*t for t in a))
        peak = max(peak, bound)
    return ceil_log2(count) + peak


def recover_witness(query, g, p, h, center, k, N, base):
    """Return one integer exponent from a nonempty query."""
    if not query(center, k, N, h):
        return None
    while k:
        k -= 1
        bound = isqrt(N)
        for x in range(-bound, bound+1):
            offset = center + x*base**k
            if query(offset, k, N-x*x, h):
                center, N = offset, N-x*x
                break
        else:
            raise ArithmeticError("positive parent count but no positive child")
    if pow(g, center, p) != h:
        raise ArithmeticError("invalid signed exponent")
    return center


def order_from_queries(witness, p, g, shape):
    a, base = shape.a, shape.base
    for x in range(1, min(p-1, 4*a*base)+1):
        if pow(g, x, p) == 1:
            return x
    maximum = max(4*a*base, (p-2)//base**a+1)
    best = p-1
    for k in range(1, a+1):
        for t in range(4*a, maximum+1):
            value = witness(t*base**k, k, shape.budget, 1)
            if value is not None:
                if value <= 0:
                    raise ArithmeticError("nonpositive order witness")
                best = min(best, value)
    return best


class BallLog:
    """Integer-ball solver. Inputs promise a prime p and two units."""

    def __init__(self, p, g, h, *, shape=None, integer=False, use_gaussians=False):
        if p < 2 or (p <= 10**6 and not trial_prime(p)):
            raise ValueError("p must be prime")
        if not 0 < g < p or not 0 < h < p:
            raise ValueError("expected nonzero field elements")
        self.p, self.g, self.h = p, g, h
        self.n = ceil_log2(p)
        self.stats = Counter()
        self.trace = []
        self.integer = integer
        self.use_gaussians = use_gaussians
        self.shape = shape
        if p >= 5:
            self.shape = shape or Shape.default(p)
            self.shape.check(p)
            d = self.shape.digits
            self.by = 1 << ((self.n+d-1)//d)
            self.boxes = tuple(prefix_boxes(p-1, self.by, d))
        self._cached = lru_cache(maxsize=512)(self._one_frequency)

    def _one_frequency(self, matrix, linear, box, N, b):
        return ball_frequency(matrix, linear, box, N, b, self.stats,
                              integer=self.integer, use_gaussians=self.use_gaussians)

    def prime_residue(self, lift, N, W, r):
        q = r-1
        w, logs = positive_log_table(r, lift.bases())
        A, c = lift.logs_mod(r, logs)
        c = tuple((x+W*sum(row[i] for row in A)) % q for i, x in enumerate(c))
        b = self.n+ceil_log2(r)
        total = 0
        self.stats["auxiliary_primes"] += 1
        for box in self.boxes:
            count = ball_size(len(A), N)*prod(hi-lo for lo, hi in box)
            numerator = (r*q//2 * count) << (48*b+2)
            for t in range(1, q//2+1):
                matrix = tuple(tuple(Q((t*v) % q, q) for v in row) for row in A)
                linear = tuple(Q((t*v) % q, q) for v in c)
                fr, fi = negative_transform(r, w, t, 24*b)
                sr, si = self._cached(matrix, linear, box, N, b)
                numerator += (1 if t*2 == q else 2)*(fr*sr-fi*si)
                self.stats["frequency_calls"] += 1
            denom = q << (48*b+2)
            value = round_ratio(numerator, denom)
            if not (count <= value <= q*count and 4*abs(numerator-value*denom) < denom):
                raise ArithmeticError("unverified weighted recovery")
            self.stats["weighted"] += 1
            total = (total+value) % r
        return total

    def query(self, center, k, N, h):
        if not (0 <= N <= self.shape.budget and 0 <= k <= self.shape.a):
            raise ValueError("query outside the promised ball")
        self.stats["queries"] += 1
        if not k or N == 0:
            return int(pow(self.g, center, self.p) == h)
        p = self.p
        W = isqrt(N)
        lift = shifted_lift(p, self.g, h, self.shape, self.by, center, k, W)
        bases = lift.bases()
        height = lift_height(lift, N, W, self.boxes)
        scale = 1 << ceil_log2(8*(height+3))
        truncated = weighted = 0
        modulus_p = 1
        for r in moduli(p, bases, height):
            z = self.prime_residue(lift, N, W, r)
            product_p = product_r = 1
            for s in moduli(p, bases, height):
                if s != r:
                    product_p = product_p*s % p
                    product_r = product_r*s % r
            a = z*pow(product_r, -1, r) % r
            truncated += (scale*a)//r
            weighted = (weighted+a*product_p) % p
            modulus_p = modulus_p*r % p
        count = (round_ratio(truncated, scale)*modulus_p-weighted) % p
        if count > ball_size(k, N):
            raise ArithmeticError("count exceeds the number of vectors")
        self.trace.append((center, k, N, h, count))
        return count

    def witness(self, center, k, N, h):
        return recover_witness(self.query, self.g, self.p, h, center, k, N, self.shape.base)

    def solve(self):
        if self.p < 5:
            return next((i for i in range(self.p-1) if pow(self.g, i, self.p) == self.h), None)
        shape = self.shape
        step = shape.base**shape.a
        for start in range(0, self.p-1, step):
            value = self.witness(start, shape.a, shape.budget, self.h)
            if value is not None:
                order = order_from_queries(self.witness, self.p, self.g, shape)
                answer = value % order
                if pow(self.g, answer, self.p) != self.h:
                    raise ArithmeticError("exponent does not verify")
                return answer
        return None


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--integer", action="store_true",
                        help="fixed-point elementary functions throughout (very slow)")
    parser.add_argument("--gaussian-short", action="store_true",
                        help="use narrow Gaussians even on very short y axes")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    solver = BallLog(args.p, args.g, args.h, integer=args.integer,
                     use_gaussians=args.gaussian_short)
    answer = solver.solve()
    if args.trace:
        print(solver.shape)
        for c, k, n, h, count in solver.trace:
            print(f"center={c}, rank={k}, radius2={n}, target={h}, matches={count}")
        print(dict(sorted(solver.stats.items())))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
