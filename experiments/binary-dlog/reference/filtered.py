"""Degree-filtered interpolation with a checkable finite rank certificate.

The binary40 example uses the 40-bit field itself as the auxiliary field.
This variant permits smaller s by checking the needed rank bounds directly.
It is separate from the asymptotic two-interpolation solver.
"""

from itertools import product
from math import isqrt

from .packed import Packed


def powers(field, z, degree, start=1):
    data = [start]
    for _ in range(degree):
        data.append(field.mul(data[-1], z))
    return data


def taylor(packed, coefficients, root):
    """Taylor rows at root, all basis polynomials processed simultaneously.

    The coefficient at index j is a vector with one lane per polynomial.
    The substitution T -> T+root acts on each binary digit independently.
    """
    v = list(coefficients)
    bit, a = 1, root
    while bit < len(v):
        for j in range(len(v)):
            if j & bit and v[j]:
                v[j-bit] ^= packed.scale(v[j], a)
        bit <<= 1
        a = packed.field.square(a)
    return v


def transpose(packed, vectors):
    """With vectors as columns, return the rows in a new packed format."""
    p = Packed(packed.field, len(vectors))
    rows = [p.pack(packed.at(v, i) for v in vectors) for i in range(packed.width)]
    return p, rows


class Filtered:
    """A fixed degree-d presentation, split q=s*s and specified factor L.

    The routine checks all assumptions used for its finite certificate.
    It expects the whole auxiliary field supplied as a binary polynomial
    basis and the sample set already embedded into that basis.
    """

    def __init__(self, F, s, d, alpha, zs, L):
        self.F, self.s, self.d, self.alpha, self.zs, self.L = F, s, d, alpha, tuple(zs), L
        self.q, self.N = q, N = s*s, F.order-1
        self.step, rem = divmod(N, L)
        if (q**d != F.order or rem or self.step % (q-1) or d < 2 or L < 2
                or not 0 < alpha < F.order or len(set(zs)) != len(zs)
                or len(zs) <= d*(s+1)):
            raise ValueError("incompatible finite parameters")
        if any(not 0 < z < F.order or F.power(z, q) != z for z in zs):
            raise ValueError("samples must be in k^x")
        self.fx = [F.power(alpha, q**i) for i in range(d)]
        self.gx = [F.power(x, s) for x in self.fx]
        if len(set(self.fx)) != d:
            raise ValueError("alpha lacks full relative degree")
        self.totals = [(u, v) for u in range(d, d*s+1) for v in range(d, d*s+1)
                       if (s*u-v) % (q-1) == 0]
        # A single projected ratio of order L is a certificate of
        # uniqueness on this exponent component, even for arbitrary lambda.
        self.primitive = self._ratio_witness()
        self.certificate = self._prove_order_bound()

    def _ratio_witness(self):
        F, alpha, L = self.F, self.alpha, self.L
        z0 = self.zs[0]
        # For this small verification only, check primality of L by division.
        if any(L % r == 0 for r in range(2, isqrt(L)+1)):
            raise ValueError("this finite test expects a prime component")
        for z in self.zs[1:]:
            h = F.power(F.div(alpha ^ z, alpha ^ z0), self.step)
            if h != 1:
                assert F.power(h, L) == 1
                return (z0, z, h)
        raise ArithmeticError("no projected primitive ratio")

    def _pair_kernel(self, degree, R=None):
        F = self.F
        p = Packed(F, 2*(degree+1))
        rows = []
        for z in self.zs:
            y = F.power(z, self.s)
            rows.append(p.pack(powers(F, y, degree) +
                               powers(F, z, degree, 1 if R is None else R[z])))
        return p, p.kernel(rows)

    def _prove_order_bound(self):
        """Certify W(z^s)=G(z) at both lists of roots for all pairs."""
        degree = self.d*(self.s+1)
        p, kernel = self._pair_kernel(degree)
        b, coeffs = transpose(p, kernel)
        orders = []
        for start, roots in [(0, self.gx), (degree+1, self.fx)]:
            for xi in roots:
                rows = taylor(b, coeffs[start:start+degree+1], xi)
                attainable = list(b.increases(rows))
                if len(attainable) != len(kernel):
                    raise ArithmeticError("zero component in the auxiliary space")
                orders.append(attainable)
        e = max(h % self.s for hs in orders for h in hs)
        diffs = [a for a in range(1, self.s)
                 if (1+a) % self.s <= e and (1-a) % self.s <= e]
        # Three distinct candidates would give distinct offsets a, b and
        # a difference b-a in the allowed set.
        if any((a-b) % self.s in diffs for a in diffs for b in diffs):
            raise ArithmeticError("the certificate does not bound each list by two")
        return dict(rank=p.width-len(kernel), columns=p.width, dim=len(kernel),
                    orders=orders, e=e, differences=diffs)

    def _digits(self, b, selection, jets):
        s, e = self.s, self.certificate["e"]
        out = []
        for jet in jets:
            obs = [i for i in b.increases(v & selection for v in jet) if i]
            candidates = [p for p in obs if all((1+r-p) % s <= e for r in obs)]
            if not candidates:
                return ()
            assert len(candidates) <= 2
            out.append(candidates)
        return out

    def recover(self, R):
        """Recover t where R[z]=lambda*(alpha+z)^(t*N/L)."""
        F, s, d, q = self.F, self.s, self.d, self.q
        if any(not 0 < R.get(z, 0) < F.order for z in self.zs):
            raise ValueError("invalid sample")
        p, kernel = self._pair_kernel(d*s, R)
        basis = list(p.degree_basis(kernel, d*s+1))
        if not basis:
            raise ArithmeticError("empty solution space")
        b, coeffs = transpose(p, [v for u, w, v in basis])
        jets = []
        for start, roots in [(0, self.gx), (d*s+1, self.fx)]:
            for xi in roots:
                jets.append(taylor(b, coeffs[start:start+d*s+1], xi)[:s+1])
        candidates = set()
        budget_pairs = 0
        before_exact = 0
        for u, v in self.totals:
            selection = b.pack(b.mask if a <= u and h <= v else 0 for a, h, _ in basis)
            if not selection:
                continue
            lists = self._digits(b, selection, jets)
            if not lists:
                continue
            us = [a for a in product(*lists[:d]) if sum(a) == u]
            vs = [a for a in product(*lists[d:]) if sum(a) == v]
            if us and vs:
                budget_pairs += 1
            for high, low in product(us, vs):
                before_exact += 1
                x = sum((s*high[i]-low[i])*q**i for i in range(d))
                y, rem = divmod(x, self.step)
                if not rem and 0 <= y < self.L:
                    candidates.add(y)
        z0, z1, ratio = self.primitive
        target = F.div(R[z1], R[z0])
        found = [v for v in candidates if F.power(ratio, v) == target]
        if len(found) != 1:
            raise ArithmeticError("failed projected ratio check")
        t = found[0]
        x = t*self.step
        scalar = F.div(R[z0], F.power(self.alpha ^ z0, x))
        if any(F.mul(scalar, F.power(self.alpha ^ z, x)) != R[z] for z in self.zs):
            raise ArithmeticError("not all samples agree")
        return dict(coordinate=t, scalar=scalar, kernel_dim=len(kernel),
                    surviving_budgets=budget_pairs, degree_matches=before_exact,
                    exact_division_matches=len(candidates))

