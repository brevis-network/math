"""Small prime arithmetic for the F_256 transfer experiments.

Floating point is used only where every product and partial sum is an
exact integer. For larger inputs a single operand is split in two limbs.
"""

from hashlib import sha256
from math import isqrt
import numpy as np


class PrimePanel:
    def __init__(self, p):
        if p < 2 or any(p % a == 0 for a in range(2, isqrt(p)+1)):
            raise ValueError("this finite test requires a prime modulus")
        self.p = p

    def reduce(self, a):
        return (a.astype(np.int64) % self.p).astype(np.float64)

    def product(self, a, b):
        # All matrix entries are in [0,p). This includes the two factors
        # at recursive calls. A bound using absolute values also covers
        # partial sums in a different order.
        a = np.asarray(a, dtype=np.float64)
        b = np.asarray(b, dtype=np.float64)
        k, p = a.shape[1], self.p
        if k*(p-1)**2 < 1 << 53:
            return self.reduce(a @ b)
        if k*max(4095, (p-1) // 4096)*(p-1) >= 1 << 53:
            return self._toom(a, b)
        assert k*max(4095, (p-1) // 4096)*(p-1) < 1 << 53
        h = np.floor(a / 4096)
        lo = (a - h*4096) @ b
        hi = self.reduce(h @ b)
        assert k*4095*(p-1)+4096*(p-1) < 1 << 53
        return self.reduce(lo + 4096*hi)

    def _toom(self, a, b):
        """Multiply 46-bit residues using five exact products of small digits."""
        assert self.p < 1 << 46 and a.shape[1]*(7*65535)**2 < 1 << 53

        def digits(x):
            m = np.floor(x / 65536)
            h = np.floor(m / 65536)
            return x - m*65536, m - h*65536, h

        a0, a1, a2 = digits(a)
        b0, b1, b2 = digits(b)
        c0 = a0 @ b0
        c4 = a2 @ b2
        plus = (a0+a1+a2) @ (b0+b1+b2)
        minus = (a0-a1+a2) @ (b0-b1+b2)
        double = (a0+2*a1+4*a2) @ (b0+2*b1+4*b2)
        c2 = (plus+minus)*0.5 - c0 - c4
        odd = (plus-minus)*0.5
        c3 = (double-c0-4*c2-16*c4-2*odd)/6
        c1 = odd-c3
        out = c4.astype(np.int64)
        for c in (c3, c2, c1, c0):
            out = (out*65536 + c.astype(np.int64)) % self.p
        return out.astype(np.float64)

    def minor(self, a):
        """Pivot rows, pivot columns, and inverse of the resulting minor."""
        m, n = a.shape
        if n <= 1 or m == 0:
            i = np.flatnonzero(a)
            if not len(i):
                return i, i, np.zeros((0, 0))
            t = pow(int(a[i[0], 0]), -1, self.p)
            return i[:1], np.array([0]), np.array([[float(t)]])
        b = n//2
        I, K, B = self.minor(a[:, :b])
        mask = np.ones(m, dtype=bool)
        mask[I] = False
        rest = np.flatnonzero(mask)
        U = self.product(B, a[I, b:])
        S = self.reduce(a[rest, b:] - self.product(a[np.ix_(rest, K)], U))
        J, H, C = self.minor(S)
        J = rest[J]
        U = U[:, H]
        D = self.product(C, self.product(a[np.ix_(J, K)], B))
        out = np.empty((len(I)+len(J),)*2)
        r = len(I)
        out[:r, :r] = self.reduce(B + self.product(U, D))
        out[:r, r:] = self.reduce(-self.product(U, C))
        out[r:, :r] = self.reduce(-D)
        out[r:, r:] = C
        return np.r_[I, J], np.r_[K, H+b], out

    def kernel(self, matrix, panel=384):
        """Return a basis of the kernel and a certificate of its dimension."""
        m, n = matrix.shape
        assert 0 <= matrix.min() and matrix.max() < self.p
        a = matrix.astype(np.float64)
        rest = np.arange(m)
        pivots = []
        hash_rows = sha256()
        for l in range(0, n, panel):
            r = min(n, l+panel)
            i, k, B = self.minor(a[rest, l:r])
            I = rest[i]
            K = k+l
            assert len(K) == len(I) == len(set(I)) == len(set(K))
            # Verify each pivot matrix and the non-pivot panel reductions.
            assert np.array_equal(self.product(B, a[np.ix_(I, K)]), np.eye(len(I)))
            hash_rows.update(np.column_stack((I, K)).astype("<u4").tobytes())
            U = self.product(B, a[I, l:])
            a[I, l:] = U
            pivots.append((l, I, K))
            keep = np.ones(len(rest), dtype=bool)
            keep[i] = False
            rest = rest[keep]
            for j in range(0, len(rest), 512):
                t = rest[j:j+512]
                reduced = self.reduce(a[t, l:] - self.product(a[np.ix_(t, K)], U))
                assert not reduced[:, :r-l].any()
                a[t, l:] = reduced
        pivot_cols = np.concatenate([K for _, _, K in pivots])
        free = np.setdiff1d(np.arange(n), pivot_cols)
        assert len(pivot_cols)+len(free) == n
        sol = np.zeros((n, len(free)))
        sol[free, :] = np.eye(len(free))
        for l, I, K in reversed(pivots):
            sol[K] = self.reduce(-self.product(a[I, l:], sol[l:]))
        for j in range(0, m, 256):
            assert not self.product(matrix[j:j+256].astype(np.float64), sol).any()
        return sol.astype(np.int64), dict(rank=int(len(pivot_cols)),
                columns=n, rows=m, panel=panel, minor_sha256=hash_rows.hexdigest(),
                free=list(map(int, free)))


if __name__ == "__main__":
    rng = np.random.default_rng(217)
    count = 0
    for p in (2, 11, 641, 61681, 65537, 6700417, 15790321):
        solver = PrimePanel(p)
        for m, n, rank in ((8, 9, 3), (2, 3, 0), (5, 10, 5), (64, 72, 42),
                           (32, 32, 31), (7, 3, 3), (100, 100, 97)):
            x = rng.integers(p, size=(m, rank), dtype=np.int64)
            y = rng.integers(p, size=(rank, n), dtype=np.int64)
            a = (x @ y) % p
            v, st = solver.kernel(a, 13)
            assert not ((a @ v) % p).any() and v.shape[1] >= n-rank
            count += 1
        a = rng.integers(p, size=(17, 8302), dtype=np.int64)
        b = rng.integers(p, size=(8302, 8), dtype=np.int64)
        assert np.array_equal(solver.product(a.astype(float), b.astype(float)), (a @ b) % p)
    assert PrimePanel(65537).product(np.array([[65536]], dtype=np.uint32),
                                      np.array([[65536]], dtype=np.uint32))[0, 0] == 1
    P = 67280421310721
    big = PrimePanel(P)
    for k in (1, 20, 377, 8301):
        a = rng.integers(P, size=(6, k))
        b = rng.integers(P, size=(k, 7))
        a[0, :] = P-1
        b[:, 0] = P-1
        assert np.array_equal(big.product(a, b), (a.astype(object) @ b.astype(object)) % P)
    print(count, "small kernels, seven long products and four 46-bit products verified")

