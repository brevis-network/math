"""Exact checks for research/detshort.md, sections 2 through 5.

Run from the project root with python3 -BS -Werror tests/check_detshort.py.
The inputs are small integer matrices. All polynomial coefficients and
linear algebra use integers or fractions. No field instance is loaded.
"""

from collections import Counter
from fractions import Fraction
from math import factorial, prod
from random import Random

SEED = 910232


def zero(n, m):
    return [[0] * m for _ in range(n)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    assert len(a[0]) == len(b)
    cols = tr(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def add(a, b, sign=1):
    assert len(a) == len(b) and len(a[0]) == len(b[0])
    return [[x + sign * y for x, y in zip(u, v)] for u, v in zip(a, b)]


def minor(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def det(a):
    """Fraction-free elimination with exact divisions."""
    a = [row.copy() for row in a]
    n, previous, sign = len(a), 1, 1
    for i in range(n - 1):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        for k in range(i + 1, n):
            for j in range(i + 1, n):
                value = a[i][i] * a[k][j] - a[k][i] * a[i][j]
                a[k][j], rest = divmod(value, previous)
                assert rest == 0
        previous = a[i][i]
    return sign * a[-1][-1]


def reduce_columns(a, order=None):
    """Return pivot columns and representations of the dependent columns."""
    n = len(a[0])
    basis = {}
    relations = {}
    pivots = []
    for j in range(n) if order is None else order:
        col = [row[j] for row in a]
        rel = [int(i == j) for i in range(n)]
        for i, (old, coords) in basis.items():
            c = col[i]
            col = [u - c * v for u, v in zip(col, old)]
            rel = [u - c * v for u, v in zip(rel, coords)]
        i = next((i for i, x in enumerate(col) if x), None)
        if i is None:
            relations[j] = rel
        else:
            scale = Fraction(1, col[i])
            basis[i] = ([scale * x for x in col], [scale * x for x in rel])
            pivots.append(j)
    return pivots, relations


def rank(a):
    return len(reduce_columns(a)[0])


def inverse(a):
    n = len(a)
    aug = [row + v for row, v in zip(a, eye(n))]
    pivots, rel = reduce_columns(aug)
    assert pivots == list(range(n))
    out = tr([[-x for x in rel[n + i][:n]] for i in range(n)])
    assert mul(a, out) == eye(n)
    return out


def coefficients(values):
    """Recover an integer polynomial from consecutive samples starting at 0.

    The last two samples are extra checks beyond the degree bound.
    """
    row = values[:]
    answer = [0] * len(values)
    falling = [1]
    for i in range(len(values)):
        a, rest = divmod(row[0], factorial(i))
        assert rest == 0
        for j, x in enumerate(falling):
            answer[j] += a * x
        row = [b - a for a, b in zip(row, row[1:])]
        falling = [y - i * x for x, y in zip(falling + [0], [0] + falling)]
    assert answer[-2:] == [0, 0]
    while len(answer) > 1 and answer[-1] == 0:
        answer.pop()
    return answer


def krylov(a, e):
    block = e
    out = [row.copy() for row in block]
    for _ in range(1, len(a) // len(e[0])):
        block = mul(a, block)
        for row, new in zip(out, block):
            row.extend(new)
    return out


def point(t, b, original, z):
    """Build both directions of (8) and the mirrored matrix of (9)."""
    m = t * b
    unit = eye(m)
    e = [row[:b] for row in unit]
    reverse = [unit[(t - 1 - j // b) * b + j % b] for j in range(m)]
    left = eye(m)
    for j in range(t // 2):
        for i in range(b):
            left[(t - 1 - j) * b + i][j * b + i] = z
    transformed = mul(mul(left, original), tr(left))
    shift, mirrored_shift = zero(m, m), zero(m, m)
    for i in range(m):
        j = (i - b) % m
        shift[i][j] = z ** (i // b)
        mirrored_shift[i][j] = z ** ((-(i // b)) % t)
    a = mul(shift, transformed)
    j = mul(reverse, tr(shift))
    mirror = mul(mul(mul(mirrored_shift, reverse), tr(transformed)), reverse)
    assert mul(j, e) == e
    assert mul(j, tr(a)) == mul(mirror, j)
    k = krylov(a, e)
    lam = tr(krylov(tr(a), e))
    mirrored_k = krylov(mirror, e)
    assert mul(j, tr(lam)) == mirrored_k
    w = mul(mul(lam, a), k)
    return k, lam, w, mirrored_k, transformed, a, left, shift, reverse


def check_extremes(t, b, original, counts):
    m = t * b
    # All t powers are explicit. A block of W has degree at most (2t-1)(t+1).
    bound = m * (2 * t - 1) * (t + 1)
    leading = [det(minor(original, range(j*b), range(j*b))) for j in range(1, t)]
    assert det(original) and all(leading)
    samples = [[] for _ in range(4)]
    tails = [[] for _ in range(1, t)]
    for z in range(bound + 3):
        k, lam, w, mirror, transformed, *_ = point(t, b, original, z)
        for out, mat in zip(samples, (k, lam, w, mirror)):
            out.append(det(mat))
        for j, tail in enumerate(tails, 1):
            head = range(j * b)
            assert det(minor(transformed, head, head)) == leading[j-1]
            indices = range(m - j*b, m)
            tail.append(det(minor(transformed, indices, indices)))
    right, left, whole, mirrored = map(coefficients, samples)
    lo = b * t * (t-1) * (t+1) // 6
    hi = b * sum((t-i)**2 for i in range(1, t)) + 2*b*(t*t//4)
    assert not any(right[:lo]) and right[lo] == prod(leading)
    assert len(mirrored) == hi + 1 and mirrored[-1] == prod(leading)
    assert len(left) - 1 + b*t*(t-1)//2 == hi
    assert any(whole) and len(whole) - 1 <= 3*m*t*t
    for j, tail in enumerate(tails, 1):
        poly = coefficients(tail)
        assert len(poly) - 1 == 2*b*min(j, t-j)
        assert poly[-1] == leading[j-1]
        counts['tail minors'] += 1
    counts['polynomial matrices'] += 1
    return right, left


def convolution(a, b, degree):
    out = zero(len(a[0]), len(b[0][0]))
    for i in range(max(0, degree+1-len(b)), min(degree+1, len(a))):
        out = add(out, mul(a[i], b[degree-i]))
    return out


def approximants(moments):
    """Advance one order at a time to check the divide-and-conquer formulas."""
    b = len(moments[0])
    n = 2*b
    shift = [0]*b + [1]*b
    delta = shift[:]
    s = [[row + [-(i == j and k == 0) for j in range(b)]
          for i, row in enumerate(block)] for k, block in enumerate(moments)]
    basis = [eye(n)]
    for k in range(len(s)):
        residual = convolution(s, basis, k)
        order = sorted(range(n), key=lambda j: (delta[j], j))
        pivots, rel = reduce_columns(residual, order)
        low, high = zero(n, n), zero(n, n)
        for j in pivots:
            high[j][j] = 1
            delta[j] += 1
        for j, vector in rel.items():
            for i in range(n):
                low[i][j] = vector[i]
        basis = [convolution(basis, [low, high], d) for d in range(k+2)]
        assert convolution(s, basis, k) == zero(b, n)
    for d in range(len(s)):
        assert convolution(s, basis, d) == zero(b, n)
    for j in range(n):
        lead = max((d+shift[i], i, row[j])
                   for d, block in enumerate(basis)
                   for i, row in enumerate(block) if row[j])
        assert lead == (delta[j], j, 1)
    return basis, shift, delta


def toeplitz_inverse(moments):
    t, b = (len(moments) + 1) // 2, len(moments[0])
    n = 2*b
    basis, shift, delta = approximants(moments)
    # Reverse each entry with its own exponent. Keep the leading coefficients.
    sharp = [zero(n, n) for _ in range(max(delta)+1)]
    for d, block in enumerate(basis):
        for i, row in enumerate(block):
            for j, x in enumerate(row):
                if x:
                    assert delta[j] >= shift[i] + d
                    sharp[delta[j]-shift[i]-d][i][j] = x
    # Recurrence for just the last b columns of the inverse series.
    first = inverse(sharp[0])
    series = [[row[b:] for row in first]]
    for d in range(1, 2*t + 1):
        acc = convolution(sharp[1:], series, d-1)
        series.append(mul(first, add(zero(n, b), acc, -1)))
    assert convolution(sharp, series, 0) == [row[b:] for row in eye(n)]
    assert all(convolution(sharp, series, d) == zero(n, b)
               for d in range(1, 2*t + 1))
    # Formula (6) as two successive coefficient products.
    v = []
    for d in range(2*t - 1):
        v.append([series[d+1-delta[j]][j] if d+1 >= delta[j] else [0]*b
                  for j in range(n)])
    g = zero(t*b, t*b)
    for j in range(t):
        positive = [v[t-1+j-i] for i in range(t)]
        for i in range(t):
            block = convolution(basis, positive, i)
            for r in range(b):
                g[i*b+r][j*b:(j+1)*b] = block[r]
    return g, sum(max(0, t-d) for d in delta)


def check_at_point(t, b, original, z, counts):
    m = t*b
    k, lam, w, _, _, a, left, shift, reverse = point(t, b, original, z)
    moments = []
    for i in range(2*t - 1):
        u = min(i, t-1)
        v = i-u
        moments.append(minor(w, range(u*b, (u+1)*b), range(v*b, (v+1)*b)))
    for i in range(m):
        for j in range(m):
            assert w[i][j] == moments[i//b+j//b][i%b][j%b]
    g0, h = toeplitz_inverse(moments)
    assert h == m - rank(w)
    g = mul(reverse, g0)
    assert mul(mul(w, g), w) == w
    assert tr(g) == mul(tr(g0), reverse)
    wrong = mul(mul(w, mul(g0, reverse)), w)
    counts['wrong reversals detected'] += int(wrong != w)
    core = mul(mul(k, g), lam)
    diff = add(inverse(a), core, -1)
    indices = reduce_columns(diff)[0]
    correction_rank = len(indices)
    assert correction_rank <= h
    if indices:
        u = minor(diff, range(m), indices)
        rows = reduce_columns(tr(u))[0]
        v = mul(inverse(minor(diff, rows, indices)), minor(diff, rows, range(m)))
        correction = mul(u, v)
    else:
        correction = zero(m, m)
    assert correction == diff
    result = mul(mul(tr(left), add(core, correction)), mul(shift, left))
    assert result == inverse(original)
    counts['Toeplitz checks'] += 1
    counts['singular W'] += int(h != 0)
    counts['nonzero corrections'] += int(correction_rank != 0)
    return (rank(k), rank(lam), m-h, correction_rank), wrong[0][0]


def check_defects(counts):
    expected = [(3, 4, 3, 1), (4, 3, 3, 1), (3, 3, 3, 1)]
    for i, edits in enumerate(([(1, 0, -1)], [(1, 2, -2)], [(1, 0, -1), (2, 1, -2)])):
        matrix = eye(4)
        for u, v, x in edits:
            matrix[u][v] = x
        right, left = check_extremes(4, 1, matrix, counts)
        ranks, wrong = check_at_point(4, 1, matrix, 1, counts)
        assert ranks == expected[i]
        if i == 0:
            assert right == [0]*10 + [1, 0, -1]
            assert left == [0]*8 + [-1, 0, -4, 0, -6, 0, -4, 0, -1]
            assert wrong == -49 and point(4, 1, matrix, 1)[2][0][0] == 1
            print(f"wrong reversal gives entry {wrong}, expected 1")
        print(f"defect {i+1} (rank K, rank Lambda, rank W, correction rank) = {ranks}")


def check_stride_permutations(counts):
    """Check the two power ranges used for the initial Toeplitz matrix."""
    for t in (1, 2, 4, 8):
        for b in (1, 2, 3):
            m = t*b
            units = eye(m)
            move = [units[i-1] for i in range(m)]
            start = minor(units, range(m), range(0, m, t))
            right = krylov(move, start)
            left = tr(krylov(tr(move), mul(tr(move), start)))
            assert sorted(right) == sorted(units)
            assert sorted(left) == sorted(units)
            reverse = [(t-1-i//b)*b+i%b for i in range(m)]
            matrix = mul(left, minor(right, range(m), reverse))
            assert sorted(matrix) == sorted(units)
            for i in range(m-b):
                for j in range(m-b):
                    assert matrix[i][j] == matrix[i+b][j+b]
            counts['stride permutations'] += 1


def check_bounds():
    def f(x, y, z):
        return x+y + max(0, (x+y)*z - x*y)**2 / Fraction(4*x*y*z)

    assert f(1, 1, 1) == Fraction(9, 4)
    assert f(1, 1, Fraction(1, 2)) == 2
    cost = 1 + Fraction(1, 3) + f(4, Fraction(11, 3), Fraction(11, 3))
    assert cost == Fraction(1417, 144)
    for a, copies, target in [(Fraction(2, 7), 3, Fraction(69, 7)),
                              (Fraction(2, 9), 4, Fraction(89, 9))]:
        high = 10 - a/2
        refresh = 9 + copies*a
        assert cost < target and high == refresh == target
        assert max(Fraction(59, 6), Fraction(28, 3)+a, 9+a, 6+4*a) < target
        assert 8+3*a < 9
        print(f"a = {a}, initial kernel = {cost}, total exponent = {target}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(SEED)
    counts = Counter()
    check_stride_permutations(counts)
    for t, b in [(2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (5, 1)]:
        for _ in range(3):
            low, high = eye(t*b), eye(t*b)
            for i in range(t*b):
                for j in range(i):
                    low[i][j] = rng.randint(-2, 2)
                    high[j][i] = rng.randint(-2, 2)
            mat = mul(low, high)
            check_extremes(t, b, mat, counts)
            for z in (1, 2):
                check_at_point(t, b, mat, z, counts)
    # Include non-unit integer leading coefficients and the length-one edge.
    for t, b in [(1, 1), (1, 2), (2, 2), (3, 1)]:
        mat = eye(t*b)
        for i in range(t*b):
            mat[i][i] = (-1)**i * (i+2)
        check_extremes(t, b, mat, counts)
        check_at_point(t, b, mat, -1, counts)
    check_defects(counts)
    check_bounds()
    for name, value in sorted(counts.items()):
        print(f"{name} = {value}")
    print("All exact integer-polynomial and rational matrix checks passed.")


if __name__ == "__main__":
    main()
