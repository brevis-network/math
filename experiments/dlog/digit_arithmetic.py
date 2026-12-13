"""Exact arithmetic common to the reference calculation and interval verifier."""

from dataclasses import dataclass
from math import isqrt, prod


def balanced_digits(n):
    """ceil(sqrt(8 n / (5 ceil(log2 n)))) using integers only."""
    return min(n, 1 + isqrt((8*n-1) // (5*max(1, (n-1).bit_length()))))


def digits_of(value, base, d):
    if not 0 <= value < base**d:
        raise ValueError("out of digit range")
    return tuple(value // base**i % base for i in range(d))


def prefix_boxes(stop, base, d):
    """Disjoint, half-open digit boxes. Coordinate 0 is least significant."""
    digits = digits_of(stop, base, d)
    for pivot, value in enumerate(digits):
        if value:
            yield ((0, base),) * pivot + ((0, value),) + tuple(
                (v, v + 1) for v in digits[pivot + 1:]
            )


def trial_prime(r):
    return r >= 2 and all(r % j for j in range(2, isqrt(r) + 1))


@dataclass(frozen=True)
class Lift:
    u: tuple
    v: tuple

    def bases(self):
        return tuple(x for row in self.u for x in row) + self.v

    def upper_bound(self, box):
        # All bases are positive. Maximize every exponent simultaneously.
        d = len(self.v)
        top = tuple(hi - 1 for lo, hi in box)
        x, y = top[:d], top[d:]
        size = prod(hi - lo for lo, hi in box)
        peak = prod(self.u[i][j] ** (x[i] * y[j])
                    for i in range(d) for j in range(d))
        return size * peak * prod(v**b for v, b in zip(self.v, y))

    def logs_mod(self, r, logs):
        matrix = tuple(tuple(logs[x % r] for x in row) for row in self.u)
        return matrix, tuple(logs[x % r] for x in self.v)


def lift_coefficients(p, g, h, base, d):
    u = tuple(tuple(pow(g, base**(i + j), p) for j in range(d))
              for i in range(d))
    inverse = pow(h, -1, p)
    return Lift(u, tuple(pow(inverse, base**j, p) for j in range(d)))
