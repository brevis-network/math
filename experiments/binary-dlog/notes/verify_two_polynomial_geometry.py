"""Verify the elliptic origin of the -DEXAMPLE8 interpolation test.

Run with sage -python notes/verify_two_polynomial_geometry.py.
The input power table in the C++ companion is synthetic.  In particular
this check does not use Hecke equations and does not claim a nontrivial
large cofactor when n=4.
"""

from sage.all import EllipticCurve, GF, PolynomialRing, prime_divisors


def main():
    d, n, s = 8, 4, 256
    q = s*s
    R = PolynomialRing(GF(2), "X")
    X = R.gen()
    J = GF(2**128, name="a", modulus=X**128+X**7+X**2+X+1)
    a = J.gen()
    M = 2**128-1
    assert a.multiplicative_order() == M
    t = a**(M//(q-1))
    K = GF(q, name="u", modulus=t.minpoly())
    u = K.gen()
    C = t**129
    assert C.to_integer() == 0x6c97e08d4b5489af25c57ce7b880021d
    E0 = EllipticCurve(K, [1,0,0,0,u**258])
    E = EllipticCurve(J, [1,0,0,0,C**2])
    count = E0.cardinality()
    assert count % (d*d) == 0
    P = E(J.from_integer(0x8cad5e8cf82546c9f3514e54b495fd65),
          J.from_integer(0xc660b1165db681754224530ad96bb329))
    Q = E(P[0]**q,P[1]**q) - P
    assert Q[0]**q == Q[0] and Q[1]**q == Q[1]
    assert d*Q == E(0) and (d//2)*Q != E(0)
    assert 512*P == E(0) and 256*P != E(0)
    assert len({P[0]**(q**i) for i in range(d)}) == d
    assert P[0]**(q**4) == C/P[0]
    beta = 1/P[0]
    assert beta.to_integer() == 0xed189e72e31a85c37983586ab1ac6bbd

    # Independently count the trace set in K.  For each prime divisor
    # of M exhibit an observed ratio whose order has full valuation.
    c = u**129
    missing = set(prime_divisors(M))
    number = 0
    first = None
    y, z = K.one(), J.one()
    norm_power = M//(2**n-1)
    generator = a**norm_power
    logs = {generator**i: i for i in range(2**n-1)}
    assert len(logs) == 2**n-1
    target = generator**7
    witnesses = {}
    for i in range(q-1):
        if (y+c/y).trace() == 1:
            number += 1
            f = 1 + beta*z
            # Synthetic labels for the fifteen-element input group.
            # These are used only to check the interface identity.
            assert target**logs[f**norm_power] == f**(7*norm_power)
            if missing:
                if first is None:
                    first = f
                for p in tuple(missing):
                    if (f/first)**(M//p) != 1:
                        witnesses[int(p)] = i
                        missing.remove(p)
        y *= u
        z *= t
    assert not missing
    assert 2*number+2 == 2*(q+1)-count
    print(f"d={d} s={s} q={q} #E(K)={count} ratios checked for {len(witnesses)} primes")
    print(f"observations={number} test exponent={7*(M//(2**n-1))}")


if __name__ == "__main__":
    main()
