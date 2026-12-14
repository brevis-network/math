"""Optional independent check. Run with sage -python tests/check_examples_sage.py."""
from sage.all import GF, ZZ, PolynomialRing
from check_published import EXAMPLES

if not __debug__:
    raise RuntimeError("run with assertions enabled")
A = PolynomialRing(GF(2), "X")
for n, tail, g, h, period, exponent in EXAMPLES:
    f = A.gen()**n + A(ZZ(tail).digits(2))
    assert f.is_irreducible()
    K = GF(2**n,modulus=f,name="a")
    def elt(x):
        return A(ZZ(x).digits(2))(K.gen())
    base,target = elt(g),elt(h)
    assert base.multiplicative_order() == period
    if exponent is None:
        assert target**period != 1
    else:
        assert 0 <= exponent < period and base**exponent == target
    print(f"n={n}  modulus={f}  g={g}  h={h}  verified")
print(f"{len(EXAMPLES)} Sage checks passed")
