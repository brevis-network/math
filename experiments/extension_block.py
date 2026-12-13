"""Single-root recovery in polynomial auxiliary space by small LLL blocks.

Use the polynomial basis and field promises of extension.py. For each
block, the first LLL vector represents a polynomial annihilated by Y-T
modulo the block modulus and the shifted defining polynomial. Its small
norm lets us stream a single *signed* coefficient of the product.

The paired solver inherits the small-input shapes of extension_root.py.
Both solvers use extension.limits for H. It uses the actual degrees and
coefficient sums of the bases, along with digit upper endpoints. For a
ball only the height bound uses the enclosing cube. A block is closed
at 2*m*D credited bits and complete blocks cover at least 2*m*(H+3)
bits. The search can stop as soon as these tests pass, without adding
an allowance for an incomplete final block.
"""

from dataclasses import dataclass
from itertools import product
from math import isqrt

from flint import fmpq

from digit_arithmetic import balanced_digits, prefix_boxes, trial_prime
from dlog import ceil_log2, prime_residue
from dyadic import round_ratio
from extension import (ExtensionLog, at_point, eval_mod, lift_data, limits,
                       one, times)
from extension_root import RootLog, combine
from theta_lattice import _lll


@dataclass(frozen=True)
class Schedule:
    rule: tuple
    bits: int
    block_bits: int
    total_bits: int
    cap: int
    shift: int


@dataclass(frozen=True)
class Block:
    places: tuple
    modulus: int
    vector: tuple


def parameters(q, rule, data, boxes, cap, shift):
    """Compute the bit thresholds for one shift, before testing root supply."""
    if not 0 <= shift < cap:
        raise ValueError("shift must be in [0, cap)")
    m = len(rule)
    shifted = (rule[0]+shift*q,) + rule[1:]
    _, bits = limits(data, boxes, shifted)
    growth = ceil_log2(max(1, sum(shifted)))
    D = m+ceil_log2(m)+(2*m-2)*growth
    return Schedule(shifted, bits, 2*m*D, 2*m*(bits+3), cap, shift)


def odd_primes(p, cap):
    for r in range(3, cap+1, 2):
        if r != p and trial_prime(r):
            yield r


def batches(p, bases, schedule):
    """Regenerate complete blocks in a deterministic order using one buffer."""
    rule = schedule.rule
    places = []
    bits = total = 0
    for r in odd_primes(p, schedule.cap):
        for t in range(r):
            if (pow(t, len(rule), r) == eval_mod(rule, t, r)
                    and all(eval_mod(u, t, r) for u in bases)):
                places.append((r, t))
                bits += r.bit_length()-1
                break
        if bits >= schedule.block_bits:
            yield tuple(places)
            total += bits
            if total >= schedule.total_bits:
                return
            places, bits = [], 0


def plan(p, q, rule, data, boxes, *, first_cap=16):
    """Try all shifts below each doubling cap without storing a prime table."""
    if first_cap < 2 or q != p**len(rule):
        raise ValueError("inconsistent cap or field size")
    bases = data.bases()
    cap = first_cap
    while True:
        available = sum(r.bit_length()-1 for r in odd_primes(p, cap))
        for shift in range(cap):
            s = parameters(q, rule, data, boxes, cap, shift)
            # Both thresholds are nondecreasing in the shift.
            if available < max(s.block_bits, s.total_bits):
                break
            if sum(r.bit_length()-1 for group in batches(p, bases, s)
                   for r, _ in group) >= s.total_bits:
                return s
        cap *= 2


def multiplier(p, rule, places):
    """Construct one small multiplier in the power basis, low degree first."""
    m = len(rule)
    B, T = 1, 0
    for r, t in places:
        T = combine(T, B, t, r)
        B *= r
    # Synthetic division gives C=(F(Y)-F(T))/(Y-T) modulo B.
    # No derivative or inverse of a root difference is needed.
    C = [1]*m
    for i in range(m-2, -1, -1):
        C[i] = (C[i+1]*T-rule[i+1]) % B
    if (C[0]*T-rule[0]) % B:
        raise ArithmeticError("the combined point is not a root")
    rows = [tuple(fmpq(B*int(i == j)) for i in range(m)) for j in range(m-1)]
    rows.append(tuple(map(fmpq, C)))
    first = _lll(tuple(rows))[0]
    if any(x.q != 1 for x in first):
        raise ArithmeticError("nonintegral lattice vector")
    u = tuple(map(int, first))
    if any((a-u[-1]*c) % B for a, c in zip(u, C, strict=True)):
        raise ArithmeticError("vector outside the multiplier lattice")
    # The determinant is +/- B^(m-1), prime to p, before and after LLL.
    if not any(x % p for x in u):
        raise ArithmeticError("multiplier vanishes modulo the characteristic")
    growth = max(1, sum(rule))**(2*m-2)
    if (growth*sum(map(abs, u)))**(2*m) > B**(2*m-1):
        raise ArithmeticError("block fails the required norm bound")
    return Block(places, B, u)


def blocks(p, bases, schedule):
    """Form LLL vectors only after choosing a shift with enough usable roots."""
    total = 0
    for places in batches(p, bases, schedule):
        total += sum(r.bit_length()-1 for r, _ in places)
        yield multiplier(p, schedule.rule, places)
    if total < schedule.total_bits:
        raise ArithmeticError("insufficient complete blocks")


def fold(p, bases, schedule, modulus, stats, *, omit=False):
    """Compute the multiplier product and CRT product modulo one small number.

    If omit is set, modulus is the current prime r. Divide that prime out
    of its block before multiplying the moduli to obtain P/r modulo r.
    The polynomial product still includes every block.
    """
    a = one(len(schedule.rule))
    value = 1
    for block in blocks(p, bases, schedule):
        stats["lll_calls"] += 1
        if not omit:
            stats["blocks"] += 1
            stats["max_block_bits"] = max(stats["max_block_bits"], block.modulus.bit_length())
        a = times(a, block.vector, schedule.rule, modulus)
        factor = block.modulus
        if omit and factor % modulus == 0:
            factor //= modulus
        value = value*factor % modulus
    return a, value


def recover(p, q, data, schedule, scalar, stats):
    """Recover one signed product coefficient modulo q and extract the count."""
    bases = data.bases()
    a, pq = fold(p, bases, schedule, q, stats)
    j = next((i for i, x in enumerate(a) if x % p), None)
    if j is None:
        raise ArithmeticError("multiplier product vanished in the residue field")
    stats["nonconstant_coordinates"] += int(j != 0)
    stats["shifted"] += int(schedule.shift != 0)
    stats["max_cap"] = max(stats["max_cap"], schedule.cap)
    scale = 1 << ceil_log2(8*schedule.cap)
    total = fractional = 0
    for places in batches(p, bases, schedule):
        for r, t in places:
            ar, pr = fold(p, bases, schedule, r, stats, omit=True)
            w = scalar(at_point(data, t, r), r)
            stats["root_evaluations"] += 1
            digit = ar[j]*w*pow(pr, -1, r) % r
            total = (total+digit*pq*pow(r, -1, q)) % q
            fractional += scale*digit // r
    # The true coefficient is in [-P/8, P/8]. Truncation contributes
    # at most 1/8 to the fractional sum, so the nearest integer is exact.
    coefficient = (total-round_ratio(fractional, scale)*pq) % q
    return -coefficient*pow(a[j], -1, q) % q


class BlockLog(RootLog):
    """Paired signed-ball search with one streamed reconstruction per query."""

    def query(self, center, k, N, h):
        if not (0 <= k <= self.shape.a and 0 <= N <= self.shape.budget):
            raise ValueError("query outside the promised ball")
        self.stats["queries"] += 1
        if not k or not N:
            return int(self.g_power(center) == h)
        W = isqrt(N)
        data = self.data(center, k, W, h)
        enclosing = tuple(((0, 2*W+1),)*k + box for box in self.boxes)
        s = plan(self.p, self.q, self.rule, data, enclosing)

        def scalar(point, r):
            return self.prime_residue(point, N, W, r)

        return recover(self.p, self.q, data, s, scalar, self.stats)


class BlockPrefixLog(ExtensionLog):
    """Polynomial-space prefix solver, using the basic scalar routine by default."""

    def __init__(self, p, rule, g, h, *, scalar=prime_residue):
        super().__init__(p, rule, g, h, scalar=scalar)
        self.n = ceil_log2(self.q)
        self.d = balanced_digits(self.n)
        self.base = 1 << ((self.n+self.d-1)//self.d)
        self.data = lift_data(g, h, self.rule, self.q, self.base, self.d)

    def prefix(self, u):
        if not 0 <= u < self.q:
            raise ValueError("invalid prefix")
        if not u:
            return 0
        boxes = tuple(x+y for x, y in product(prefix_boxes(u, self.base, self.d),
                                              prefix_boxes(self.q-1, self.base, self.d)))
        s = plan(self.p, self.q, self.rule, self.data, boxes)

        def scalar(point, r):
            return self.scalar(self.n, point, boxes, r, self.stats)

        value = recover(self.p, self.q, self.data, s, scalar, self.stats)
        if value > u:
            raise ArithmeticError("count exceeds prefix length")
        return value


if __name__ == "__main__":
    for solver in (BlockLog, BlockPrefixLog):
        example = solver(2, (1, 1), (0, 1), (1, 1))
        print(solver.__name__, "field", example.q, "least", example.solve())
        print(dict(sorted(example.stats.items())))
