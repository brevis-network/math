"""Integer-only elementary functions for the reference calculation.

All public approximations return integers divided implicitly by 2**bits.
The absolute error is less than 2**(-bits), including for complex values
(pairs of integers). The proof uses only geometric series, a Taylor
remainder, and the error recurrence for repeated squaring.
"""

from functools import lru_cache
from math import isqrt

from flint import fmpq as Q


def round_ratio(numerator, denominator):
    """Nearest integer, breaking exact half-integer ties upwards."""
    if denominator <= 0:
        raise ValueError("denominator must be positive")
    return (2*numerator + denominator) // (2*denominator)


def rounded_shift(value, shift):
    if shift < 0:
        return value << (-shift)
    if not shift:
        return value
    return (value + (1 << (shift - 1))) >> shift


@lru_cache(maxsize=128)
def pi_fixed(bits):
    """Machin's formula, bounding the error before the final rounding."""
    guard = (bits + 1).bit_length() + 12
    p = bits + guard
    scale = 1 << p

    def atan_reciprocal(q):
        power, odd, sign, value = q, 1, 1, 0
        while power <= scale:
            value += sign * (scale // (power * odd))
            power *= q*q
            odd += 2
            sign = -sign
        return value

    # For each arctangent at most p terms were truncated to integers.
    # The alternating remainder is below one unit at precision p.
    if 20 * (p + 1) >= 1 << (guard - 1):
        raise ArithmeticError("insufficient guard bits for pi")
    value = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
    return rounded_shift(value, guard)


@lru_cache(maxsize=4096)
def inverse_sqrt(x, bits):
    """Floor of 2**bits / sqrt(x) for a positive rational x."""
    x = Q(x)
    if x <= 0:
        raise ValueError("positive radicand required")
    return isqrt((int(x.q) << (2 * bits)) // int(x.p))


@lru_cache(maxsize=128)
def _degree(p):
    degree, factorial = 0, 1
    target = 1 << (p + 3)
    while factorial < target:
        degree += 1
        factorial *= degree + 1
    return degree


def _exp_small(real, imag, p):
    """Horner evaluation of exp(z) with |z| <= 1/2, in units of 2**(-p)."""
    scale = 1 << p
    half = scale >> 1
    if 4 * (real*real + imag*imag) > scale*scale:
        raise ArithmeticError("range reduction failed")
    a, b = scale, 0
    for j in range(_degree(p), 0, -1):
        # Rounding after division by j*2**p. Doing the shift first gives
        # the same floor as the full division, including for negative x.
        bias = half * j
        u = ((a*real - b*imag + bias) >> p) // j
        v = ((a*imag + b*real + bias) >> p) // j
        a, b = scale + u, v
    return a, b


def _exp_pi(w, turns, bits):
    """Approximate exp(-pi*w + 2*pi*i*turns), w>=0, |turns|<=1/2.

    After division by 2**k the exact argument has modulus at most 1/4.
    At precision p the rounded argument differs by < 4 units. The Taylor
    tail is < 1 unit and the accumulated Horner error is < 2 units. Since
    exp is 2-Lipschitz on the half disk the initial error is < 16 units.
    A squaring changes absolute error E<=1 to at most 3E+2**(-p).
    Thus 2*k+12 guard bits suffice before final componentwise rounding.
    """
    if bits < 1 or w < 0 or abs(turns) > Q(1, 2):
        raise ValueError("invalid exponent or precision")
    if w >= bits:
        return 0, 0
    if w == 0 and turns == 0:
        return 1 << bits, 0
    k = (int(w.ceil()) + 1).bit_length() + 4
    p = bits + 2*k + 12
    pi = pi_fixed(p)
    real = round_ratio(-pi * int(w.p), int(w.q) << k)
    imag = round_ratio(2 * pi * int(turns.p), int(turns.q) << k)
    a, b = _exp_small(real, imag, p)
    for _ in range(k):
        a, b = rounded_shift(a*a - b*b, p), rounded_shift(2*a*b, p)
    return rounded_shift(a, p - bits), rounded_shift(b, p - bits)


@lru_cache(maxsize=8192)
def gaussian_fixed(w, bits):
    return _exp_pi(Q(w), Q(0), bits)[0]


@lru_cache(maxsize=8192)
def _octant(x, bits):
    return _exp_pi(Q(0), x, bits)


def unit_fixed(turns, bits):
    """Compute a root of unity via exact octant reduction."""
    x = Q(turns)
    quarter = round_ratio(4 * int(x.p), int(x.q))
    y = x - Q(quarter, 4)
    a, b = _octant(abs(y), bits)
    if y < 0:
        b = -b
    return ((a, b), (-b, a), (-a, -b), (b, -a))[quarter % 4]
