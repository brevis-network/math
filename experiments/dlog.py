"""Streaming fixed-point reference algorithm for the discrete Gaussian proof.

Run small mathematical examples with
    python3 dlog.py 7 2 4 --trace
    python3 dlog.py 7 2 3

The prime is an input promise. All scalar rounding here is on integers.
The constants in the uniform proof make the algorithm impractical on large
instances. See verify_dlog.py for separate interval-arithmetic checks.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import count, product
from math import prod

from flint import fmpq as Q

from digit_arithmetic import balanced_digits, lift_coefficients, prefix_boxes, trial_prime
from dyadic import gaussian_fixed, inverse_sqrt, round_ratio, rounded_shift, unit_fixed
from gaussian_boxes import normalize_mask, rational_grid
from theta_lattice import geometry, transformed_points


def ceil_log2(x):
    if x < 1:
        raise ValueError("positive integer required")
    return (x - 1).bit_length()


@dataclass(frozen=True)
class Precision:
    """The uniform precision choices for one auxiliary prime."""
    b: int
    dimension: int

    @property
    def first(self):
        return 64 * ceil_log2(self.b + 1)

    @property
    def budget(self):
        return 64 * self.b

    @property
    def width_bits(self):
        return ceil_log2(128 * (self.b + 1))

    @property
    def lam(self):
        return self.b + self.dimension * self.width_bits


@lru_cache(maxsize=16)
def fixed_mask(m):
    """Form the parity-corrected filter with a common binary denominator."""
    mesh = 1 << ((ceil_log2(4*m) + 1) // 2)
    support = mesh**2
    bits = 4*m + 2
    work = bits + 8
    root = inverse_sqrt(Q(3), work)
    values = []
    for u in range(support + 1):
        e = gaussian_fixed(Q(u*u, 3*support), work)
        a = rounded_shift(2 * e * root, 2*work + ceil_log2(mesh) - bits)
        values.append(Q(a, 1 << bits))
    return mesh, normalize_mask(values)


def windows(lo, hi, level, params):
    """Yield exactly the signed one-coordinate details used at this level.

    On intervals of polynomial length one narrow Gaussian per point works
    at every precision. Its nonzero levels cancel identically. For all
    longer intervals the number of terms is independent of their length
    except through its logarithm.
    """
    if hi - lo <= params.first:
        if level == 0:
            width = Q(1, 1 << params.width_bits)
            for x in range(lo, hi):
                yield Q(x), width, Q(1)
        return
    m = params.first << level
    if m > params.budget:
        raise ValueError("the exact final level is never evaluated")
    for j in ((level, level-1) if level else (level,)):
        sign = 1 if j == level else -1
        mesh, mask = fixed_mask(params.first << j)
        for center, width, weight in rational_grid(lo, hi, mesh, mask):
            yield center, width, sign * weight


def sparse_levels(box, params):
    """Depth-first enumeration with pruning by total precision cost."""
    def walk(i, remaining, levels):
        if i == len(box):
            yield levels
            return
        lo, hi = box[i]
        yield from walk(i+1, remaining, levels+(0,))
        if hi - lo > params.first:
            level = 1
            while (params.first << level) <= remaining:
                cost = params.first << level
                yield from walk(i+1, remaining-cost, levels+(level,))
                level += 1
    yield from walk(0, params.budget, ())


def fixed_box(matrix, linear, box, params, stats):
    """Two integer accumulators, interpreted with denominator 2**(110 lambda)."""
    d = len(linear)
    lam = params.lam
    work, output = 128*lam, 110*lam
    total_real = total_imag = 0
    for levels in sparse_levels(box, params):
        stats["multi_indices"] += 1
        # itertools.product stores the individual finite windows, never
        # the exponentially long list of all tuples.
        grids = (windows(lo, hi, level, params)
                 for (lo, hi), level in zip(box, levels))
        for terms in product(*grids):
            centers, widths, weights = zip(*terms)
            data = geometry(matrix, widths)
            coefficient = prod(weights) * prod(widths[d:])
            volume_sq = prod(data.prefix_sq, start=Q(1))
            recip = inverse_sqrt(volume_sq, work)
            # All weights and widths are dyadic. Strip trailing zero bits
            # before multiplying the last two fixed-point factors.
            den = int(coefficient.q)
            if den & (den - 1):
                raise ArithmeticError("non-dyadic Gaussian coefficient")
            multiplier = int(coefficient.p) * recip
            if not multiplier:
                continue
            zeros = (multiplier & -multiplier).bit_length() - 1
            multiplier >>= zeros
            shift = 3*work + den.bit_length() - 1 - output - zeros
            for norm, phase in transformed_points(
                    data, linear, widths, centers, 64*lam, stats):
                a, b = unit_fixed(phase, work)
                if norm:
                    factor = multiplier * gaussian_fixed(norm, work)
                    total_real += rounded_shift(factor * a, shift)
                    total_imag += rounded_shift(factor * b, shift)
                else:
                    total_real += rounded_shift(multiplier * a, shift-work)
                    total_imag += rounded_shift(multiplier * b, shift-work)
    return total_real, total_imag


def negative_transform(r, w, t, bits):
    """One F_t. Its powers are regenerated instead of stored."""
    real = imag = 0
    x = 1
    for s in range(r-1):
        a, b = unit_fixed(Q(-t*s, r-1), bits)
        real += x * a
        imag += x * b
        x = x*w % r
    return real, imag


def positive_log_table(r, bases):
    """Exhaustive search, keeping only the logarithms that will be used."""
    wanted = {v % r for v in bases}
    for w in range(2, r):
        x, logs = 1, {}
        for j in range(r-1):
            if x in wanted:
                logs[x] = j
            x = x*w % r
            if x == 1:
                break
        if j == r-2 and x == 1 and wanted == logs.keys():
            return w, logs
    raise ArithmeticError("no suitable generator")


def prime_residue(n, lift, boxes, r, stats, box_evaluator=fixed_box):
    """Exact weighted reconstruction, rounded once per box and prime."""
    w, logs = positive_log_table(r, lift.bases())
    matrix, linear = lift.logs_mod(r, logs)
    params = Precision(n + ceil_log2(r), 2*len(linear))
    root_bits = 24*params.b
    combined = root_bits + 110*params.lam
    q = r - 1
    residue = 0
    stats["auxiliary_primes"] += 1
    for box in boxes:
        size = prod(hi - lo for lo, hi in box)
        # t=0 contributes (sum of all nonzero representatives)*box size.
        numerator = (r*q//2 * size) << combined
        for t in range(1, q//2+1):
            ev = tuple(tuple(Q(t*v % q, q) for v in row) for row in matrix)
            co = tuple(Q(t*v % q, q) for v in linear)
            fr, fi = negative_transform(r, w, t, root_bits)
            sr, si = box_evaluator(ev, co, box, params, stats)
            # The two opposite frequencies contribute conjugate values.
            numerator += (1 if 2*t == q else 2) * (fr*sr - fi*si)
        denominator = q << combined
        integer = round_ratio(numerator, denominator)
        if not (size <= integer <= q*size and
                4*abs(numerator - integer*denominator) < denominator):
            raise ArithmeticError("weighted recovery failed its consistency check")
        residue = (residue + integer) % r
        stats["weighted"] += 1
    return residue


def lift_height(lift, boxes):
    """Bound Z by 2**height without constructing the large integer."""
    d = len(lift.v)
    total, peak = 0, 0
    for box in boxes:
        total += prod(hi - lo for lo, hi in box)
        top = tuple(hi-1 for lo, hi in box)
        x, y = top[:d], top[d:]
        bits = sum(a*b*ceil_log2(u) for a, row in zip(x, lift.u)
                   for b, u in zip(y, row))
        bits += sum(a*ceil_log2(v) for a, v in zip(y, lift.v))
        peak = max(peak, bits)
    return ceil_log2(total) + peak


def moduli(p, bases, height):
    """Regenerable prime stream. Its product is at least 8 times the bound."""
    lower = 0
    for r in count(3, 2):
        if r == p or not all(x % r for x in bases) or not trial_prime(r):
            continue
        yield r
        lower += r.bit_length() - 1
        if lower >= height + 3:
            return


def streamed_lift_mod_p(p, lift, boxes, stats, box_evaluator=fixed_box):
    """A modular CRT correction with no full product or residue table."""
    bases = lift.bases()
    height = lift_height(lift, boxes)
    # At most height+3 primes occur. Bound the total fractional error by 1/8.
    scale = 1 << ceil_log2(8*(height + 3))
    fractional = result = 0
    product_p = 1
    for r in moduli(p, bases, height):
        residue = prime_residue(ceil_log2(p), lift, boxes, r, stats, box_evaluator)
        cofactor_r = cofactor_p = 1
        for s in moduli(p, bases, height):
            if s != r:
                cofactor_r = cofactor_r * s % r
                cofactor_p = cofactor_p * s % p
        a = residue * pow(cofactor_r, -1, r) % r
        fractional += (scale*a) // r
        result = (result + a*cofactor_p) % p
        product_p = product_p * r % p
    return (result - round_ratio(fractional, scale) * product_p) % p


class PrimeLog:
    digit_count = staticmethod(balanced_digits)
    evaluate_box = staticmethod(fixed_box)

    def __init__(self, p, g, h):
        if p < 2 or (p <= 10**6 and not trial_prime(p)):
            raise ValueError("p must be prime")
        if not 0 < g < p or not 0 < h < p:
            raise ValueError("use nonzero field elements represented in [1,p)")
        self.p, self.g, self.h = p, g, h
        n = ceil_log2(p)
        self.d = self.digit_count(n)
        self.base = 1 << ((n + self.d - 1) // self.d)
        self.lift = lift_coefficients(p, g, h, self.base, self.d)
        self.stats = Counter()
        self.trace = []

    def prefix(self, u):
        if not 0 <= u < self.p:
            raise ValueError("prefix outside 0,...,p-1")
        if u == 0:
            return 0
        boxes = tuple(a+b for a, b in product(
            prefix_boxes(u, self.base, self.d), prefix_boxes(self.p-1, self.base, self.d)))
        residue = streamed_lift_mod_p(self.p, self.lift, boxes, self.stats,
                                      self.evaluate_box)
        answer = -residue % self.p
        if answer > u:
            raise ArithmeticError("the count exceeds the prefix length")
        self.trace.append((u, residue, answer))
        return answer

    def solve(self):
        if self.p == 2:
            return 0
        lo, hi = 0, self.p - 1
        if self.prefix(hi) == 0:
            return None
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if self.prefix(mid):
                hi = mid
            else:
                lo = mid
        if pow(self.g, lo, self.p) != self.h:
            raise ArithmeticError("invalid exponent")
        return lo


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("p", "g", "h"):
        parser.add_argument(name, type=int)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    solver = PrimeLog(args.p, args.g, args.h)
    answer = solver.solve()
    if args.trace:
        print(f"d={solver.d}, B={solver.base}")
        for u, residue, total in solver.trace:
            print(f"U={u}: Z mod p={residue}, C={total}")
        print(dict(sorted(solver.stats.items())))
    print("least x:", answer if answer is not None else "no solution")


if __name__ == "__main__":
    main()
