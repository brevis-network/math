"""Exact fixed examples for notes/fast-tate.md, Section 5.

Run with sage -python checks/short_multiplier.py. No input is read.
Each block closes at W >= 2^h instead of using h separate primes.
This keeps the exact NTL reductions small while retaining both height bounds.
"""

from math import prod

from sage.all import GF, QQ, ZZ, PolynomialRing, crt, matrix, pari, prime_range


R = PolynomialRing(ZZ, "T")
T = R.gen()
DELTA = QQ(3) / 4

# (p, F, shift, bases, forced double root (ell,t), expected power-basis output)
# The same signed sum 3*b0^5*b2^2 - b1^4 is used throughout.
CASES = (
    (7, T + 6, 1, (R(2), R(6), R(3)), None, (2,)),
    (2, T**2 + T + 1, 2, (T + 1, T, T), (13, 6), (1, 1)),
    (5, T**3 + T + 1, 1, (T**2 + 1, T**2, 2*T**2 + 2*T + 1),
     (109, 6), (4, 4, 2)),
    (2, T**4 + T + 1, 1, (T**3 + 1, T**2, T**3 + T + 1),
     (283, 190), (1, 1, 1, 1)),
)


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def ceil_log2(n):
    return int(n - 1).bit_length()


def norm(poly):
    return sum(abs(c) for c in poly.list())


def vanishes(poly, ell):
    """Zero as a polynomial modulo ell, not just zero at a chosen root."""
    return all(c % ell == 0 for c in poly.list())


def fixed_roots(p, shifted, bases, forced, cutoff):
    """One good root per prime. Include the designated double root first."""
    if forced:
        yield tuple(map(ZZ, forced))
    lower = max(3, 1 + 2 * len(bases) * (shifted.degree() - 1))
    poly = pari(shifted)
    for ell in prime_range(lower, min(8192, cutoff + 1)):
        if ell == p or (forced and ell == forced[0]):
            continue
        for t in sorted(map(ZZ, poly.polrootsmod(ell))):
            if all(b(t) % ell for b in bases):
                yield ell, t
                break


def exact_reduction(basis):
    """Also certify the returned LLL basis by rational Gram-Schmidt."""
    reduced, change = basis.LLL(delta=DELTA, algorithm="NTL:LLL",
                                fp=None, transformation=True)
    check(abs(change.det()) == 1 and change * basis == reduced, "unimodular")
    gs, mu = reduced.change_ring(QQ).gram_schmidt()
    check(mu * gs == reduced, "Gram-Schmidt reconstruction")
    squares = [row.dot_product(row) for row in gs.rows()]
    for i in range(len(squares)):
        check(squares[i] > 0 and mu[i, i] == 1, "rank", i)
        for j in range(i):
            check(gs[i].dot_product(gs[j]) == 0, "orthogonality", i, j)
            check(2 * abs(mu[i, j]) <= 1, "size reduction", i, j)
        if i:
            check(squares[i] >= (DELTA - mu[i, i-1]**2) * squares[i-1],
                  "Lovasz", i)
            check(2 * squares[i] >= squares[i-1], "adjacent lengths", i)
    return R(reduced[0].list())


def check_block(p, shifted, block, W, A0, h):
    m = int(shifted.degree())
    primes, roots = map(list, zip(*block))
    combined = crt(roots, primes)
    check(W >= 2**h and prod(primes) == W, "block size")
    check(shifted(combined) % W == 0, "combined root")
    quotient, rem = (shifted - shifted(combined)).quo_rem(T - combined)
    C = R([c % W for c in quotient.list()])
    check(rem == 0 and C.degree() == m-1 and C.is_monic(), "divided difference")
    basis = matrix(ZZ, m, m)
    for j in range(m - 1):
        basis[j, j] = W
    basis[m-1] = C.list()
    check(basis.det() == W**(m-1), "determinant")
    U = exact_reduction(basis)
    check(not vanishes(U, p), "multiplier mod p")
    if m == 1:
        check(C == 1 and U == 1, "degree one")

    # Clear all fractional powers in the two inequalities of Section 5.2.
    check(norm(U)**(4*m) <= m**(2*m) * 2**(m*(m-1)) * W**(4*(m-1)),
          "first-vector bound")
    check((A0**(2*m-2) * norm(U))**(2*m) <= W**(2*m-1), "short multiplier")
    for ell, t in block:
        check(combined % ell == t, "root CRT", ell)
        check(vanishes(((T - t) * C) % shifted, ell), "kernel generator", ell)
        check(vanishes(((T - t) * U) % shifted, ell), "kernel vector", ell)
        if shifted.derivative()(t) % ell == 0:
            check(shifted.derivative(2)(t) % ell != 0, "double root", ell)
            check(not vanishes(C, ell) and vanishes((C * C) % shifted, ell),
                  "nonzero nilpotent", ell)
    return U


def check_case(p, F, shift, bases, forced, expected):
    m = int(F.degree())
    f = F.change_ring(GF(p))
    check(f.is_irreducible() and F.is_monic(), "irreducible input", m)
    check(all(b and b.degree() < m and all(0 <= c < p for c in b.list())
              for b in bases), "basis representatives", m)
    shifted = F - shift*p
    n, J, V = ceil_log2(p**m), 7, 4
    cutoff = (J + 1) * (n + 1)**7
    A0 = max(2, norm(F - T**m) + cutoff*p)
    H = 1 + ceil_log2(V) + J*ceil_log2(m*p) + (m-1)*J*ceil_log2(A0)
    h = 2*m * (m + ceil_log2(m+1) + (2*m-2)*ceil_log2(A0))
    G = 2*m * (H + 3)
    blocks = (G + h - 1) // h
    check(0 <= shift < cutoff and blocks >= 2, "fixed parameters")

    # Direct integer expansion is a separate reference for this small test.
    b0, b1, b2 = bases
    Z = 3*b0**5*b2**2 - b1**4
    z = Z % shifted
    check(Z.degree() <= (m-1)*J and norm(Z) <= V*(m*p)**J, "equation 10")
    check(norm(z) < 2**H and z.degree() == m-1, "remainder bound")

    source = fixed_roots(p, shifted, bases, forced, cutoff)
    pairs = []
    A, running = R.one(), z
    for _ in range(blocks):
        W, block = ZZ.one(), []
        while W < 2**h:
            ell, t = next(source)
            check(ell <= cutoff and ell != p and ell > 2*len(bases)*(m-1),
                  "admissible prime", ell)
            check(shifted(t) % ell == 0 and all(b(t) % ell for b in bases),
                  "good root", ell)
            W *= ell
            block.append((ell, t))
        pairs.extend(block)
        U = check_block(p, shifted, block, W, A0, h)
        A = (A * U) % shifted
        previous = running
        running = (running * U) % shifted
        check(norm(running) <= A0**(2*m-2) * norm(previous) * norm(U),
              "equation 11")

    primes = [ell for ell, _ in pairs]
    modulus = prod(primes)
    check(len(set(primes)) == len(primes) and modulus >= 2**G, "CRT size")
    reference = (A * Z) % shifted
    check(running == reference, "product of block multipliers")
    check(norm(reference)**(2*m) < 2**(2*m*H) * modulus**(2*m-1),
          "global height before rounding")
    check(8 * norm(reference) < modulus, "centered reconstruction margin")

    # Exactly one scalar value per prime supplies all m residues.
    residues = [[] for _ in range(m)]
    doubles = []
    for ell, t in pairs:
        x, y, w = (b(t) % ell for b in bases)
        value = (3 * x**5 * w**2 - y**4) % ell
        for j in range(m):
            u = (A[j] * value) % ell
            check(u == reference[j] % ell, "equation 12", ell, j)
            residues[j].append(u)
        if shifted.derivative()(t) % ell == 0:
            doubles.append((int(ell), int(t)))
            check(A(t) % ell == 0, "vanishing at a repeated root")
            # For these fixtures even the final multiplier is nonzero in
            # the quotient although evaluating it at the root gives zero.
            check(not vanishes(A, ell) and vanishes((A * A) % shifted, ell),
                  "nonzero nilpotent product", ell)
            check(value != 0 and not vanishes(reference, ell), "nonvacuous residue", ell)
            check(not vanishes(z - value, ell), "scalar differs from full remainder")
    check(doubles == ([forced] if forced else []), "repeated roots", doubles)

    recovered = []
    for j, row in enumerate(residues):
        u = crt(row, primes) % modulus
        signed = u - modulus if 2*u > modulus else u
        check(signed == reference[j], "signed coordinate", j)
        recovered.append(signed)
    a = A.change_ring(GF(p)) % f
    check(a != 0, "invertibility at the original prime")
    result = (R(recovered).change_ring(GF(p)) * a.inverse_mod(f)) % f
    check(result == Z.change_ring(GF(p)) % f, "field output")
    coordinates = tuple(int(result[j]) for j in range(m))
    check(coordinates == expected, "independent fixed answer", coordinates)
    print(f"p={p} m={m} blocks={blocks} primes={len(primes)} "
          f"double={forced} output={coordinates}")
    return len(primes), m*len(primes), recovered


if __name__ == "__main__":
    tests = [check_case(*case) for case in CASES]
    values = [v for _, _, row in tests for v in row]
    check(min(values) < 0 < max(values), "both CRT signs")
    print(f"PASS  scalar evaluations={sum(t[0] for t in tests)}  "
          f"coordinate congruences={sum(t[1] for t in tests)}")
