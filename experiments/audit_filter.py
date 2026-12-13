"""A fixed-point numerical cross-check of the Lean SmallField example.

For all units modulo 5 use the actual three-term line theta extraction,
all auxiliary frequencies, and the same bisection order as SmallField.lean.
Compare with exact powers, with the independent lifted integer, and with
the RunSmall.lean transcript. The transcript is read only after solving.
"""

from itertools import product
from math import isqrt, prod
from pathlib import Path
from ast import literal_eval

from flint import fmpq as Q

from dlog import ceil_log2, negative_transform, positive_log_table
from duplication import theta_fixed
from dyadic import gaussian_fixed, round_ratio, unit_fixed


PRIMES = (7, 11, 13, 17)
FILTER = tuple(product(range(2), repeat=2))


def bases(g, h):
    return (g, g*g % 5, pow(h, -1, 5), pow(h, -2, 5))


def literal_lift(g, h):
    """Reference only: the x-shift is one, so the exponents are 0,1,2."""
    u, v, a, b = bases(g, h)
    return sum((1+u**i*a)*(1+v**i*b) for i in range(3))


def frequency_rows(g, h, r):
    """Four inner points for the signed outer ball, all r-1 frequencies."""
    q = r-1
    u = bases(g, h)
    w, logs = positive_log_table(r, u)
    a, b, c, d = (logs[x % r] for x in u)
    for t in range(q):
        # Reduce the two coefficient entries before taking their dot
        # product, to agree exactly with the keys of ShortTheta.cache.
        slopes = (t*a % q, t*b % q)
        offsets = (t*(c+a) % q, t*(d+b) % q)
        yield w, t, [(Q(x*slopes[0]+y*slopes[1], q),
                      Q(x*offsets[0]+y*offsets[1], q)) for x, y in FILTER]


def compute(g, h, r):
    """Keep the common denominators of Z, the phase and the transform."""
    b = 3+ceil_log2(r)
    step = 1+isqrt(8*b)
    work = 8*step**2+22*b+8
    root_bits, unit_bits = 24*b, 22*b+2
    z = gaussian_fixed(Q(step**2), work)
    if z <= 0:
        raise ArithmeticError("missing positive node")
    saved = {}
    real = imag = visits = 0
    for w, t, points in frequency_rows(g, h, r):
        a = c = 0
        for slope, offset in points:
            visits += 1
            if slope not in saved:
                x, y = theta_fixed(((Q(step),),), (Q(0),), (slope/step,), work, tight=True)
                saved[slope] = (x+z-(1 << work), y)
            x, y = saved[slope]
            u, v = unit_fixed(offset, unit_bits)
            a += u*x-v*y
            c += u*y+v*x
        f, l = negative_transform(r, w, t, root_bits)
        real += f*a-l*c
        imag += f*c+l*a
    den = (r-1)*z << (unit_bits+root_bits)
    integer = round_ratio(real, den)
    assert 4*(abs(real-integer*den)+abs(imag)) < den
    return integer % r, visits, len(saved)


def retrieve(residues):
    """The same quotient correction as the streamed CRT in the paper."""
    scale = 1 << ceil_log2(8*len(PRIMES))
    total = fractional = 0
    for r, residue in zip(PRIMES, residues, strict=True):
        cofactor = prod(s for s in PRIMES if s != r)
        a = residue*pow(cofactor, -1, r) % r
        total += a*(cofactor % 5)
        fractional += scale*a // r
    return (round_ratio(fractional, scale)*(prod(PRIMES) % 5)-total) % 5


def solve(g, h):
    by_prime = [compute(g, h, r) for r in PRIMES]
    residues, visits, sizes = zip(*by_prime, strict=True)
    z = retrieve(residues)
    values = (0, int(h == 1), int(h == 1)+int(h == g), z, z+int(h == g**3 % 5))
    order = [4]
    answer = None
    if values[4]:
        lo, hi = 0, 4
        for _ in range(3):
            mid = (lo+hi)//2
            order.append(mid)
            if values[mid]:
                hi = mid
            else:
                lo = mid
        answer = hi-1
    return z, answer, sum(visits), sum(sizes), sizes, residues, tuple(order)


def check(verbose=False):
    independent = {(g, h): solve(g, h) for g, h in product(range(1, 5), repeat=2)}
    file = Path(__file__).resolve().parent / "verification" / "small.txt"
    transcript = {}
    for line in file.read_text().splitlines():
        if line and line[0].isdigit():
            g, h, prefix, val, visits, total, parts = line.split(" ", 6)
            answer = None if val == "none" else int(val)
            transcript[int(g), int(h)] = (int(prefix), answer, int(visits), int(total),
                                           tuple(literal_eval(parts)))
    assert set(transcript) == set(independent)
    seen = calls = best = 0
    if verbose:
        print("g h lift residues(7,11,13,17) C(3) least prefix-lengths")
    for (g,h), row in independent.items():
        assert row[:5] == transcript[g, h], (g, h, row)
        z, ans, visits, samples, _, residues, order = row
        lift = literal_lift(g, h)
        assert 4*lift < prod(PRIMES)
        assert residues == tuple(lift % r for r in PRIMES)
        matches = [i for i in range(4) if pow(g, i, 5) == h]
        assert z == sum(i < 3 for i in matches) == (-lift) % 5
        assert ans == (matches[0] if matches else None)
        seen += visits
        calls += samples
        best = max(best, lift)
        if verbose:
            print(g, h, lift, residues, z, ans, order)
    return len(independent), seen, calls, best


if __name__ == "__main__":
    out = check(True)
    assert out == (16, 2816, 444, 2010)
    print("Verified (pairs, visits, lattice calls, maximum lift)", out)
