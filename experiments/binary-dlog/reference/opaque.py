"""Change to the power basis of the supplied base using opaque labels.

The three callbacks are the sole means of manipulating the input field.
No label comparison, inversion, random sampling or supplied field size
is used. See oracle/BlackPrepare.lean for the query schedule.
"""

from collections.abc import Callable
from dataclasses import dataclass
from typing import TypeVar

from .solve import Result, discrete_log

T = TypeVar("T")


@dataclass(frozen=True)
class Prepared:
    modulus: int
    base: int
    target: int
    inside: bool

    @property
    def degree(self) -> int:
        return self.modulus.bit_length() - 1

    def solve(self) -> Result:
        """Use the ordinary coefficient solver with its usual size limits."""
        r = discrete_log(self.modulus, self.base, self.target)
        return r if self.inside else Result(None, r.order)


def prepare(g: T, h: T, add: Callable[[T, T], T], mul: Callable[[T, T], T],
            equal: Callable[[T, T], bool], *, cap: int | None = None) -> Prepared:
    """Prepare a single call over the smallest binary field containing g.

    Input operations must represent addition, multiplication and equality
    in one finite field of characteristic two. If h is outside F_2(g), a
    call with target one gives the order needed for the negative answer.
    An optional cap on the degree detects a failed return within that cap.
    """
    a, b = g, h
    d = 0
    while cap is None or d < cap:
        a, b = mul(a, a), mul(b, b)
        d += 1
        if equal(a, g):
            break
    else:
        raise ValueError("the base did not return within the supplied bound")
    inside = equal(b, h)
    zero = add(g, g)
    if equal(g, zero) or equal(h, zero):
        raise ValueError("expected two nonzero field elements")

    one = g
    for _ in range(d-1):
        one = mul(mul(one, one), g)
    w, a = one, g
    for _ in range(d-1):
        a = mul(a, a)
        w = mul(w, add(g, a))
    v = one
    for _ in range(d-1):
        u = mul(v, w)
        v = mul(u, u)
    c = mul(h if inside else one, v)

    # Each pair stores equal-index coefficients of the modulus and the
    # Lagrange numerator. In characteristic two, minus equals plus.
    a, b = g, c
    pairs = [(one, zero)]
    for i in range(d):
        new = []
        prev_p, prev_r = zero, zero
        for p, r in pairs:
            new.append((add(mul(p, a), prev_p),
                        add(add(mul(r, a), mul(p, b)), prev_r)))
            prev_p, prev_r = p, r
        new.append((prev_p, prev_r))
        pairs = new
        if i+1 < d:
            a, b = mul(a, a), mul(b, b)

    f = sum(int(equal(p, one)) << i for i, (p, _) in enumerate(pairs))
    y = sum(int(equal(r, one)) << i for i, (_, r) in enumerate(pairs[:-1]))
    return Prepared(f, 1 if d == 1 else 2, y, inside)
