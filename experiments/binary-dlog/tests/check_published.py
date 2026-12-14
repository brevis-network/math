"""Small independent certificates for the binary examples.

Python 3.9+, standard library only. This file does not call a logarithm
algorithm or use the reference field implementation. Bit i denotes T^i.
"""

from factor_certificates import verify_factors

# n, tail of the modulus T^n + tail, base, target, exact order, least exponent
# An absent exponent is certified by raising the target to the stated period.
EXAMPLES = [
    (40, 0x39, 2, 3, 2**40-1, 5290992207),
    (40, 0x39, 2, 0x84001, 2**40-1, 77465632428),
    (56, 0x95, 2, 3, 2**56-1, 36126906666394426),
    (64, 0x1B, 2, 3, 2**64-1, 9686038906114705801),
    (80, 0xAF, 2, 3, 2**80-1, 117897812873296865002666),
    (88, 0x3F, 2, 3, 103161669940448356241593685, None),
    (88, 0x3F, 3, 2, 2**88-1, 235927095417355643717528826),
    (96, 0x6F, 2, 3, 15845632502852867518708790067, 13663480051050738075569469381),
    (128, 0x87, 2, 3, 2**128-1, 338793687469689340204974836150077311399),
    (128, 0x87, 2, 0x84001, 2**128-1, 337945416450131721909778779848037382623),
    (160, 0x2D, 2, 3, 2**160-1, 1162654873126303090954301615372564537028089975555),
    (200, 0x2D, 2, 3, 2**200-1, 1067253840498955209004639593639918831941489064589554676176948),
    (256, 0x425, 2, 3, 2**256-1,
     22928580326165511958494515843249267194111962539778797914076675796261938307298),
    (256, 0x425, 2, 0x84001, 2**256-1,
     9539653792469888078732670094964360863759384894447507386711058903492897274559),
    (256, 0x425, 8, 2, (2**256-1)//3, None),
    (256, 0x425, 8, 64, (2**256-1)//3, 2),
    (256, 0x425, 1, 1, 1, 0),
]


def rem(x, divisor):
    assert divisor > 0
    while x.bit_length() >= divisor.bit_length():
        x ^= divisor << (x.bit_length()-divisor.bit_length())
    return x


def gcd_poly(a,b):
    while b:
        a,b = b,rem(a,b)
    return a


def product(x,y,f):
    # Carryless polynomial product by set bits, followed by long division.
    p = 0
    while y:
        least = y & -y
        p ^= x << (least.bit_length()-1)
        y ^= least
    return rem(p,f)


def power(x,e,f):
    r = 1
    for b in format(e,"b"):
        r = product(r,r,f)
        if b == "1":
            r = product(r,x,f)
    return r


def irreducible(f):
    # Any reducible f has a factor of degree i <= deg(f)/2. Each irreducible
    # of degree i divides T^(2^i)-T, detected by the corresponding gcd.
    t = 2
    for _ in range((f.bit_length()-1)//2):
        t = product(t,t,f)
        if gcd_poly(t ^ 2,f) != 1:
            return False
    return True


def check(n, tail, g, h, period, exponent):
    assert 0 < tail < 2**n and 0 < g < 2**n and 0 < h < 2**n
    f = 2**n + tail
    assert irreducible(f)
    factors = verify_factors(n)
    assert period >= 1 and (2**n-1) % period == 0
    assert power(g,period,f) == 1
    for p in set(factors):
        assert period % p or power(g,period//p,f) != 1
    if exponent is None:
        assert power(h,period,f) != 1
    else:
        assert 0 <= exponent < period and power(g,exponent,f) == h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for case in EXAMPLES:
        check(*case)
        n, tail, g, h, period, exponent = case
        print(f"n={n:3}  g={g}  h={h}  period={period}  least={exponent}")
    print(f"{len(EXAMPLES)} exact certificates verified")
