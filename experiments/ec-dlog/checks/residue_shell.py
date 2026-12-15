"""Fixed, exact examples for notes/residue-shell.md. Run with Python 3.10+.

The weight construction only propagates a row space. A separate exhaustive
check visits every residue vector and counts shells over the integers.
No curve, input file or external package is used.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import isqrt
from struct import Struct


# (B, u, epsilon). Both negative controls have p | B as well as p | D.
LATTICES = ((5, 2, 0), (7, -2, 1), (13, -3, 1), (17, 4, 0))
CONTROLS = ((10, 3, 0, 2, 5), (21, -4, 1, 3, 7))
CHARACTERISTICS = (2, 3, 5, 7)


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def bound(B, eps, h):
    return h * ((4 - eps**2) * B)**2 // 12


def norm(r, s, eps):
    return r*r + eps*r*s + s*s


def theta_rows(B, u, eps, M):
    """Direct box enumeration of V_b, with no reduction of counts yet."""
    rows = [[0] * (M + 1) for _ in range(B)]
    radius = isqrt(2*M)
    for r, s in product(range(-radius, radius + 1), repeat=2):
        j = norm(r, s, eps)
        if j <= M:
            rows[(r + u*s) % B][j] += 1
    return tuple(map(tuple, rows))


def count_by_discriminant(B, u, eps, M):
    """Independent enumeration using (2r+eps*s)^2 = 4j - D*s^2."""
    D = 4 - eps**2
    rows = [[0] * (M + 1) for _ in range(B)]
    for j in range(M + 1):
        radius = isqrt(4*j // D)
        for s in range(-radius, radius + 1):
            square = 4*j - D*s*s
            root = isqrt(square)
            if root*root != square or (root - eps*s) % 2:
                continue
            for sign in ((1, -1) if root else (1,)):
                r = (sign*root - eps*s) // 2
                rows[(r + u*s) % B][j] += 1
    return tuple(map(tuple, rows))


def insert(basis, row, p):
    """Row echelon form over F_p, including the final augmented coordinate."""
    for pivot in sorted(basis):
        scale = row[pivot]
        if scale:
            row = [(a - scale*b) % p for a, b in zip(row, basis[pivot], strict=True)]
    pivot = next((i for i, a in enumerate(row) if a), None)
    if pivot is not None:
        inv = pow(row[pivot], -1, p)
        basis[pivot] = [(a*inv) % p for a in row]


def shell_weights(rows, h, p):
    """Section 2.3, including an explicit inconsistency test."""
    size = len(rows[0])
    # Exact Kronecker substitution. Inputs have already been reduced mod p,
    # so even the largest unreduced convolution coefficient fits in 16 bits.
    check(size*(p-1)**2 < 2**16, "coefficient limb overflow", size, p)
    codec = Struct(f"<{size}H")
    mask = (1 << (16*size)) - 1

    def pack(coeffs):
        return int.from_bytes(codec.pack(*coeffs), "little")

    factors = tuple(dict.fromkeys(pack([a % p for a in v]) for v in rows))
    basis = {0: [1] + [0]*(size-1) + [1]}
    for _ in range(h):
        fresh = {}
        for row in basis.values():
            x = pack(row[:-1])
            for y in factors:
                data = ((x*y) & mask).to_bytes(codec.size, "little")
                truncated = [a % p for a in codec.unpack(data)]
                insert(fresh, truncated + [row[-1]], p)
        basis = fresh
        check(len(basis) <= size + 1, "row count")
    if size in basis:
        return None, len(basis)

    c = [0] * size
    # Use a nonzero free coordinate when possible. This makes small carry
    # examples genuinely redundant rather than picking a unique digit.
    for j in range(len(rows), min(size, 2*len(rows))):
        if j not in basis and any(row[j] for row in basis.values()):
            c[j] = 1
            break
    for pivot in sorted(basis, reverse=True):
        row = basis[pivot]
        c[pivot] = (row[-1] - sum(a*b for a, b in zip(row[:-1], c, strict=True))) % p
    return tuple(c), len(basis)


def all_vectors(counts, c, h, p):
    """Check (3) using ordinary, exact integer convolution for every w."""
    B = len(counts)
    last = max(j for j, a in enumerate(c) if a)
    # Identical *integer* theta rows give identical factors. Cache only this
    # equality and permutation symmetry, with no modular row elimination.
    labels = tuple(counts.index(row) for row in counts)

    @cache
    def weighted_sum(key):
        coeffs = [1] + [0]*last
        for b in key:
            new = [0] * (last + 1)
            for j, a in enumerate(counts[b][:last+1]):
                if a:
                    for i in range(last - j + 1):
                        new[i+j] += a * coeffs[i]
            coeffs = new
        return sum(c[j] * a for j, a in enumerate(coeffs))

    visited = 0
    for w in product(range(B), repeat=h):
        key = tuple(sorted(labels[b] for b in w))
        check(weighted_sum(key) % p == 1, "shell equation", B, h, p, w)
        visited += 1
    check(visited == B**h, "residue coverage")
    return visited


def low_digits(B, u, eps, h, c):
    """List every nonzero-weight (r,s) digit. Keep all multiplicities."""
    last = max(j for j, a in enumerate(c) if a)
    radius = isqrt(2*last)
    pairs = [(r, s, norm(r, s, eps)) for r, s in
             product(range(-radius, radius + 1), repeat=2)
             if norm(r, s, eps) <= last]
    table = defaultdict(list)

    def extend(digit, cost, raw):
        if len(digit) == h:
            if c[cost]:
                table[tuple(a % B for a in digit)].append((digit, cost, raw))
            return
        for r, s, j in pairs:
            if cost + j <= last:
                extend(digit + (r + u*s,), cost + j, raw + ((r, s),))

    extend((), 0, ())
    check(len(table) == B**h, "empty digit class")
    return table


def verify_top(initial, top, power, B, u, M):
    """Square only the nonnegative part of (7), so no rounding is involved."""
    gap = max(0, max(map(abs, top))*power - max(map(abs, initial)))
    check((gap*(B-1))**2 <= 2*M*((1 + abs(u))*power)**2, "top bound", initial, top)


def carry_sums(initial, layers, table, c, B, u, p):
    """Count with integer weights and reduce only after a whole layer."""
    states = Counter({initial: 1})
    power = 1
    for _ in range(layers):
        fresh = Counter()
        for current, mass in states.items():
            for digit, j, _ in table[tuple(a % B for a in current)]:
                q = tuple((a-d)//B for a, d in zip(current, digit, strict=True))
                fresh[q] += mass*c[j]
        power *= B
        check(sum(fresh.values()) % p == 1, "carry weight", initial, power)
        for top in fresh:
            verify_top(initial, top, power, B, u, len(c)-1)
        states = fresh
    return states


def explicit_paths(initial, layers, table, c, B):
    """Reconstruct both coordinates in (6) for each full nonzero-weight path."""
    result = Counter()
    paths = 0

    def visit(j, a, b, x, y, mass):
        nonlocal paths
        if j == layers:
            check((x + B**j*a, y + B**j*b) == initial, "digit reconstruction")
            result[a, b] += mass
            paths += 1
            return
        for (r, s), cost, _ in table[a % B, b % B]:
            visit(j+1, (a-r)//B, (b-s)//B, x+B**j*r, y+B**j*s, mass*c[cost])

    visit(0, *initial, 0, 0, 1)
    return result, paths


def reflect(table, c, B):
    """On nu=0 check exact integer signs before any mod-p reduction."""
    beta, K = 3, 64
    pairs = boundary = changed_digit = outside = 0
    for w in (*range(-12, 13), B**5+1, -B**5-1):
        other = 2
        # The second coordinate is the ordinary theta index. The first
        # coordinate w is the one represented, not k = w - beta*l.
        for (d1, d2), j, _ in table[w % B, other % B]:
            top = ((w-d1)//B, (other-d2)//B)
            for l in range(-5, 7):
                k = w - beta*l
                ll, kk = 1-l, k + beta*(2*l-1)
                reflected = beta*ll + kk
                E = l*(l-1)//2 + other*(other-1)//2
                reflected_E = ll*(ll-1)//2 + other*(other-1)//2
                check(reflected == w and reflected_E == E, "reflection")
                check((d1+B*top[0], d2+B*top[1]) == (reflected, other), "same digits")
                check((1-ll, kk+beta*(2*ll-1)) == (l, k), "involution")
                check(0 <= E <= K, "energy")
                # In (8), x=0, h=2, nu=0. Compare numerators with a common denominator.
                check(K*E + w*w == K*reflected_E + reflected**2, "same U")
                beyond = K*E + w*w > 2*32*3*K*K
                if (k >= 0) != (kk >= 0):
                    check(not beyond, "outside unmatched term")
                    boundary += 1
                elif k >= 0:
                    # Fix sample integer lifts of A_E and the shell weight.
                    left = (-1 if (l+other) % 2 else 1) * c[j] * pow(5, E, 23)
                    right = (-1 if (ll+other) % 2 else 1) * c[j] * pow(5, reflected_E, 23)
                    check(left != 0 and left + right == 0, "signed lifts")
                    pairs += 1
                    outside += beyond
                    changed_digit += (k - kk) % B != 0
    check(outside and boundary and changed_digit, "reflection coverage")
    return pairs, outside, boundary


def mixed_paths(initial, g, B, tables):
    """Equation (17) for (L, nu, w) with depths (g-1, g-1, 2g-1)."""
    def visit(j, current, raw, weight):
        if j == 2*g - 1:
            yield (raw, current), weight
            return
        h = 3 if j < g-1 else 1
        table, c = tables[h]
        residue = tuple(a % B for a in current[-h:])
        for digit, cost, pairs in table[residue]:
            q = tuple((a-d)//B for a, d in zip(current[-h:], digit, strict=True))
            yield from visit(j+1, current[:-h] + q, raw + (pairs,), weight*c[cost])

    return dict(visit(0, initial, (), 1))


def parity_parameter(low, top, B, u):
    """Invert (19) and check both the original odd coordinate and its half-shift."""
    if not low:
        z = (top-1)//2
        check(1 + 2*z == top, "odd top")
        return z, z+1
    r0 = low[0][0]
    terms = [(u, low[0][1]), (B**len(low), top)]
    for j, (r, s) in enumerate(low[1:], 1):
        terms.extend(((B**j, r), (u*B**j, s)))
    correction = sum((a % 2)*y for a, y in terms)
    z = (r0 - 1 + correction)//2
    check(1 + 2*z - correction == r0, "parity substitution")
    return z, 1 + z + sum((a//2)*y for a, y in terms)


def mixed_checks(B, u, eps, p, tables):
    """Section 7.1 with one quotient, including complete and partial top balls."""
    def flip_row(row):
        if len(row) == 1:
            return row
        r, s = row[0]
        return ((-r, -s),) + row[1:]

    paths = reflected = dropped = 0
    for g in (1, 2, 3):
        K = (2*B**g)**2
        power = B**(2*g-1)
        # V0 = ceil((a + b*sqrt(2*M3)) / denominator), exactly.
        a = ((6*isqrt(K)+4)*B**g + 4*K)*(B-1)
        b = (1+abs(u))*power
        V0 = 1 + (a + isqrt(2*bound(B, eps, 3)*b*b - 1)) // (power*(B-1))
        H = 3*V0**2
        for initial in ((-3, 0, 1), (3, 1, 8), (-1, -1, -2),
                        (3, 0, 2*power+19), (3, 0, isqrt(H)*power)):
            L, nu, w = initial
            l = (L+1)//2
            k = w - 3*l
            E = l*(l-1)//2 + nu*(nu+1)//2 + nu*k
            check(0 <= E <= K and (nu >= 0) == (k >= 0), "mixed support")
            paired = nu == 0 and w - 3*(1-l) >= 0
            reps = mixed_paths(initial, g, B, tables)
            paths += len(reps)
            check(sum(reps.values()) % p == 1, "unequal layer total", B, initial, g)
            if paired:
                opposite = mixed_paths((-L, nu, w), g, B, tables)
                check(len(opposite) == len(reps), "reflection count")
            for (raw, top), mass in reps.items():
                v, t, q = top
                reconstructed = list(top)
                for row in reversed(raw):
                    for i, (r, s) in enumerate(row, start=3-len(row)):
                        reconstructed[i] = B*reconstructed[i] + r + u*s
                check(tuple(reconstructed) == initial, "mixed coordinates")
                low = [row[0] for row in raw[:g-1]]
                z, restored = parity_parameter(low, v, B, u)
                check(restored == l, "integer half-shift")
                energy = sum(a*a for a in top)
                if not paired:
                    check(energy <= H, "lost unpaired path")
                    continue
                flipped = tuple(map(flip_row, raw))
                check(opposite[flipped, (-v, t, q)] == mass, "reflected multiplicity")
                check(all(sum(norm(r, s, eps) for r, s in row) ==
                          sum(norm(r, s, eps) for r, s in new)
                          for row, new in zip(raw, flipped, strict=True)), "mixed shell")
                zz, ll = parity_parameter([row[0] for row in flipped[:g-1]], -v, B, u)
                check((zz, ll) == (-1-z, 1-l), "reflected parity")
                check((ll-l) % 2 == 1 and w - 3*ll == k + 3*(2*l-1), "mixed sign")
                reflected += 1
                dropped += energy > H
    check(0 < dropped < reflected, "top cutoff coverage")
    print(f"B={B} p={p} mixed paths={paths} reflected={reflected} above top ball={dropped}")


def incompatible_controls():
    """An orbit of size p preserves a nonzero class, killing its theta mod p."""
    for B, u, eps, p, w in CONTROLS:
        ceiling = bound(B, eps, 4)
        radius = isqrt(2*ceiling)
        for r, s in product(range(-radius, radius+1), repeat=2):
            cost = norm(r, s, eps)
            if cost > ceiling or (r + u*s) % B != w:
                continue
            a, b = r, s
            orbit = set()
            for _ in range(p):
                orbit.add((a, b))
                check((a + u*b) % B == w and norm(a, b, eps) == cost, "rotation")
                a, b = (-a, -b) if p == 2 else (-a-b, a)
            check(len(orbit) == p and (a, b) == (r, s), "orbit size")
        for h in range(1, 5):
            M = bound(B, eps, h)
            rows = theta_rows(B, u, eps, M)
            check(rows == count_by_discriminant(B, u, eps, M), "control counts")
            check(sum(rows[w]) > 0 and all(a % p == 0 for a in rows[w]),
                  "nonempty class vanishes", B, p, w)
            # Thus the equation for (w,0,...,0) has left hand side zero.
            c, _ = shell_weights(rows, h, p)
            check(c is None, "inconsistent control accepted", B, p, h)
        print(f"Excluded control B={B} p={p} w={w} inconsistent for h=1..4")


def main():
    valid = excluded = equations = extra_equations = carries = 0
    selected = selected_equations = reflected = outside = boundary = 0
    check(shell_weights(theta_rows(5, 2, 0, 0), 0, 3) == ((1,), 1), "h=0")
    for B, u, eps in LATTICES:
        D = 4 - eps**2
        check(B == u*u - eps*u + 1 and 4*B - (eps - 2*u)**2 == D,
              "kernel lattice", B)
        ranks = defaultdict(list)
        mixed = {}
        for h in range(1, 5):
            M = bound(B, eps, h)
            rows = theta_rows(B, u, eps, M)
            direct = count_by_discriminant(B, u, eps, M)
            check(rows == direct, "theta counts", B, h)
            for p in CHARACTERISTICS:
                if B % p == 0:
                    continue
                c, rank = shell_weights(rows, h, p)
                check(c is not None, "unexpected inconsistency", B, p, h)
                ranks[p].append(rank)
                tested = all_vectors(direct, c, h, p)
                if D % p == 0:
                    # Outside the theorem. These particular systems still work.
                    excluded += 1
                    extra_equations += tested
                    continue
                valid += 1
                equations += tested
                if eps == int(p == 2):
                    selected += 1
                    selected_equations += tested
                if h > 2 and B > 7:
                    continue
                table = low_digits(B, u, eps, h, c)
                if (B, p) in ((5, 3), (7, 2)) and h in (1, 3):
                    mixed[h] = table, c
                for initial in product(range(-2, 3), repeat=h):
                    carry_sums(initial, 3, table, c, B, u, p)
                    carries += 1
                if h == 2 and (B, p) in ((5, 3), (13, 2)):
                    initial = (B**6 + 44, -B**7 - 27)
                    sums = carry_sums(initial, 7, table, c, B, u, p)
                    exact, paths = explicit_paths(initial, 7, table, c, B)
                    check(exact == sums and len(sums) > 1 and paths > 1, "path totals")
                    print(f"B={B} p={p} h=2 layers=7 paths={paths} "
                          f"top vectors={len(sums)} total={sum(sums.values())}")
                    n, far, m = reflect(table, c, B)
                    reflected += n
                    outside += far
                    boundary += m
        if mixed:
            mixed_checks(B, u, eps, 3 if B == 5 else 2, mixed)
        print(f"B={B} row ranks for h=1..4 {dict(ranks)}")
    incompatible_controls()
    print(f"Level coprime to p systems={valid} equations={equations} three-layer vectors={carries}")
    print(f"Of those, choice (1) systems={selected} equations={selected_equations}")
    print(f"Additional consistent systems with p|D={excluded} equations={extra_equations}")
    print(f"PASS  paired reflection checks={reflected} with U>2 {outside} boundary={boundary}")


if __name__ == "__main__":
    main()
