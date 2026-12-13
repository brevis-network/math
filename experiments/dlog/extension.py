"""Polynomial-space variant for a finite field given in a polynomial basis.

A finite field of cardinality q=p**m is specified by the relation
X**m=sum(rule[i]*X**i). The input promises a prime p and an irreducible
relation modulo p. Coefficients and tuples are in increasing degree order.
An unramified lift preserves counts divisible by the characteristic.
The default scalar evaluator is the same fixed-point Fourier/Gaussian
calculation as in dlog.py. Only tiny instances are suitable for execution.
"""

from collections import Counter
from itertools import count, product
from math import isqrt, prod

from digit_arithmetic import Lift, prefix_boxes, trial_prime
from dlog import ceil_log2, prime_residue
from dyadic import round_ratio


def one(m):
    return (1,) + (0,)*(m-1)


def times(a, b, rule, modulus):
    """Product in the monic quotient. Use modulus=None for exact integers."""
    m = len(rule)
    if len(a) != m or len(b) != m:
        raise ValueError("coefficient vector has wrong length")
    t = [0]*(2*m-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i+j] += x*y
    for k in range(2*m-2, m-1, -1):
        for i, c in enumerate(rule):
            t[k-m+i] += t[k]*c
    if modulus is None:
        return tuple(t[:m])
    return tuple(v % modulus for v in t[:m])


def power(a, e, rule, modulus):
    if e < 0:
        raise ValueError("negative power")
    value = one(len(rule))
    while e:
        if e & 1:
            value = times(value, a, rule, modulus)
        e //= 2
        if e:
            a = times(a, a, rule, modulus)
    return value


def eval_mod(a, t, r):
    val = 0
    for x in reversed(a):
        val = (val*t+x) % r
    return val


def lift_data(g, h, rule, q, base, d):
    """One q-th power fixes the multiplicative representatives."""
    gg = power(g, q, rule, q)
    hh = power(h, q, rule, q)
    inv = power(hh, q-2, rule, q)
    if times(hh, inv, rule, q) != one(len(rule)):
        raise ValueError("target is not a field unit")
    u = tuple(power(gg, base**i, rule, q) for i in range(2*d-1))
    return Lift(tuple(tuple(u[i+j] for j in range(d)) for i in range(d)),
                tuple(power(inv, base**i, rule, q) for i in range(d)))


def degree(a):
    return max(i for i, c in enumerate(a) if c)


def limits(data, boxes, rule):
    """Bound degree before reduction, and bit height after reduction."""
    k = len(data.u)
    total = top_deg = top_bits = 0
    for box in boxes:
        total += prod(b-a for a, b in box)
        x = tuple(b-1 for _, b in box[:k])
        y = tuple(b-1 for _, b in box[k:])
        counts = tuple(i*j for i in x for j in y) + y
        powers = tuple(zip(data.bases(), counts, strict=True))
        top_deg = max(top_deg, sum(degree(a)*e for a, e in powers))
        top_bits = max(top_bits, sum(ceil_log2(sum(a))*e for a, e in powers))
    growth = top_deg * ceil_log2(max(1, sum(rule)))
    return top_deg, top_bits+growth+ceil_log2(total)


def primes(p, bases, k, bits):
    first = max(3, k+1+sum(map(degree, bases)))
    acc = 0
    for r in count(first | 1, 2):
        if r == p or any(all(c % r == 0 for c in a) for a in bases) or not trial_prime(r):
            continue
        yield r
        acc += r.bit_length()-1
        if acc >= bits+3:
            return


def nodes(bases, k, r):
    """Regenerate the first k+1 distinct evaluation points."""
    n = 0
    for t in range(r):
        if all(eval_mod(a, t, r) for a in bases):
            yield t
            n += 1
            if n > k:
                return
    raise ArithmeticError("not enough evaluation points")


def constant_weight(t, bases, rule, k, r):
    """Constant coefficient of a Lagrange basis polynomial modulo the rule."""
    value, den = one(len(rule)), 1
    for v in nodes(bases, k, r):
        if v == t:
            continue
        linear = ((-v, 1) + (0,)*(len(rule)-2) if len(rule) > 1 else (rule[0]-v,))
        value = times(value, linear, rule, r)
        den = den*(t-v) % r
    return value[0]*pow(den, -1, r) % r


def at_point(data, t, r):
    return Lift(tuple(tuple(eval_mod(a, t, r) for a in row) for row in data.u),
                tuple(eval_mod(a, t, r) for a in data.v))


def residue(n, data, rule, k, boxes, r, stats, scalar):
    result = 0
    bases = data.bases()
    for t in nodes(bases, k, r):
        w = constant_weight(t, bases, rule, k, r)
        stats["interpolation_nodes"] += 1
        if w:
            stats["scalar_evaluations"] += 1
            val = scalar(n, at_point(data, t, r), boxes, r, stats)
            result = (result+w*val) % r
    return result


def recover(p, q, data, rule, boxes, stats, scalar=prime_residue):
    """Streaming CRT for a single nonnegative coefficient, reduced modulo q."""
    k, bits = limits(data, boxes, rule)
    select = data.bases()
    scale = 1 << ceil_log2(8*(bits+3))
    correction = total = 0
    modulus = 1
    for r in primes(p, select, k, bits):
        stats["crt_primes"] += 1
        z = residue(ceil_log2(q), data, rule, k, boxes, r, stats, scalar)
        ar = aq = 1
        for s in primes(p, select, k, bits):
            if s != r:
                ar = ar*s % r
                aq = aq*s % q
        a = z*pow(ar, -1, r) % r
        correction += scale*a // r
        total = (total+a*aq) % q
        modulus = modulus*r % q
    return (total-round_ratio(correction, scale)*modulus) % q


class ExtensionLog:
    """Least logarithm with finite prefixes in characteristic p**m."""

    def __init__(self, p, rule, g, h, *, scalar=prime_residue):
        if p < 2 or (p <= 10**6 and not trial_prime(p)):
            raise ValueError("p must be prime")
        m = len(rule)
        if (not m or len(g) != m or len(h) != m or not any(g) or not any(h)
                or not all(0 <= c < p for seq in (rule, g, h) for c in seq)):
            raise ValueError("expected canonical vectors and two nonzero field elements")
        self.p, self.q, self.rule = p, p**m, tuple(rule)
        n = ceil_log2(self.q)
        self.d = min(n, 1+isqrt((12*n-1)//(5*max(1, ceil_log2(n)))))
        self.base = 1 << ((n+self.d-1)//self.d)
        self.data = lift_data(g, h, self.rule, self.q, self.base, self.d)
        self.scalar = scalar
        self.stats = Counter()
        self.trace = []

    def prefix(self, u):
        if not 0 <= u < self.q:
            raise ValueError("invalid prefix")
        if not u:
            return 0
        boxes = tuple(a+b for a, b in product(
            prefix_boxes(u, self.base, self.d), prefix_boxes(self.q-1, self.base, self.d)))
        z = recover(self.p, self.q, self.data, self.rule, boxes, self.stats, self.scalar)
        cnt = -z % self.q
        if cnt > u:
            raise ArithmeticError("count exceeds prefix length")
        self.trace.append((u, z, cnt))
        return cnt

    def solve(self):
        if self.q == 2:
            return 0
        lo, hi = 0, self.q-1
        if not self.prefix(hi):
            return None
        while hi-lo > 1:
            mid = (lo+hi)//2
            if self.prefix(mid):
                hi = mid
            else:
                lo = mid
        return lo


if __name__ == "__main__":
    for p, rule, g, h in [
            (2, (1, 1), (0, 1), (1, 1)),
            (2, (1, 1), (1, 0), (1, 0)),
            (2, (1, 1), (1, 0), (0, 1)),
            (3, (2, 0), (0, 1), (2, 0))]:
        solver = ExtensionLog(p, rule, g, h)
        answer = solver.solve()
        print("field", solver.q, "rule", rule, "g", g, "h", h, "least", answer)
        print("prefix, coefficient modulo q, count", solver.trace)
        print(dict(solver.stats))
