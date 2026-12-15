"""Fixed checks for nearest-point theta duplication and radial Fourier inversion.

Run with Python 3 and mpmath. No files, random inputs or options are used.
The direct sums are numerical references on fixed small grids, not proofs of
the infinite-sum tail bounds or of the complexity of computing these sums.
"""

from collections import defaultdict
from itertools import product

from mpmath import mp


def phase(t):
    return mp.expjpi(2 * t)


def check_duplication(compare):
    # F = 2/d * [[p,q],[0,r]], shift c = (cx,cy)/d, xi = (fx,fy)/m.
    # The last entry is the exact multiplicity of the nearest point in F Z^2+c.
    cases = [
        ("skew", 12, 6, 2, 5, 2, -3, 2, -3, 11, 1),
        ("triple tie", 8, 4, 2, 4, 4, 3, 3, 2, 13, 3),
        ("four-way tie", 1, 1, 0, 1, 1, 1, 1, 2, 4, 4),
    ]
    keys = list(product((0, 1), range(4)))  # shift flag, half-lattice bit mask
    for label, d, p, q, r, cx, cy, fx, fy, m, multiplicity in cases:
        # Store all squared norms as integers in units 1/d^2. No floating-point
        # comparison is used to split ties or to compute a difference of minima.
        roots = [phase(mp.mpf(i) / (m*d)) for i in range(m*d)]
        points, minima, nearest = {}, {}, {}
        for s, a in keys:
            row = []
            # In all three fixtures the least singular value of F exceeds 0.6
            # and the norm of every shift is below 3. Outside this square the
            # norm therefore exceeds 12, versus a nearest distance below 3.
            for i, j in product(range(-24, 25), repeat=2):
                u, v = 2*i + (a & 1), 2*j + (a >> 1)
                x, y = p*u + q*v + s*cx, r*v + s*cy
                row.append((x*x + y*y, roots[(fx*x + fy*y) % (m*d)], (i % 2, j % 2)))
            delta = min(t[0] for t in row)
            ties = [(z, parity) for h, z, parity in row if h == delta]
            if len({parity for _, parity in ties}) != len(ties):
                raise AssertionError("two nearest points of the same parity")
            points[s, a] = row
            minima[s, a] = delta
            nearest[s, a] = [z for z, _ in ties]
        if len(nearest[1, 0]) != multiplicity:
            raise AssertionError(f"{label}: unexpected nearest-point multiplicity")

        # The initial table retains all nearest points. At tau=2^J the first
        # possible positive gap in tau*(norm^2-delta) is at least 128.
        depth = (128*d*d - 1).bit_length()
        table = {key: (mp.mpf(len(z)), mp.fsum(z)) for key, z in nearest.items()}
        weights = {}

        def weight(n):
            if n not in weights:
                weights[n] = mp.exp(-mp.pi * n / (d*d))
            return weights[n]

        for level in range(depth, -1, -1):
            tau = 1 << level
            for key in keys:
                # Independent direct sums for *every* shift and every level.
                delta = minima[key]
                mass, values = [], []
                for h, z, _ in points[key]:
                    gap = tau * (h - delta)
                    if gap <= 200*d*d:
                        w = weight(gap)
                        mass.append(w)
                        values.append(w * z)
                compare("normalized M", table[key][0], mp.fsum(mass))
                compare("normalized Z", table[key][1], mp.fsum(values))
            if level == 0:
                break

            # Equations (32) and (33) of the reference manuscript, section 25.
            # Child scale is tau, so the parent scale is tau/2.
            parent = {}
            for s, a in keys:
                mm, zz = [], []
                for b in range(4):
                    left, right = (s, a ^ b), (0, b)
                    gap = minima[left] + minima[right] - minima[s, a]
                    if gap < 0:
                        raise AssertionError("negative parallelogram gap")
                    w = weight(tau * gap)
                    mm.append(w * table[left][0] * table[right][0])
                    zz.append(w * table[left][1] * table[right][1])
                mass = mp.sqrt(mp.fsum(mm))
                parent[s, a] = (mass, mp.fsum(zz) / mass)
            table = parent

        unscaled = mp.fsum(weight(h) * z for h, z, _ in points[1, 0])
        compare("undo normalization", weight(minima[1, 0]) * table[1, 0][1], unscaled)
        if multiplicity == 4:
            # On 2 Z^2 + (1,1), the x phases at opposite odd integers cancel.
            compare("exact cancellation", table[1, 0][1], 0)
            wrong = nearest[1, 0][0]
            if abs(wrong - mp.fsum(nearest[1, 0])) < mp.mpf("0.9"):
                raise AssertionError("discarding tied nearest points went undetected")
        print(f"{label}: {depth+1} levels x 8 shifts, target multiplicity {multiplicity}")


def check_shells(compare):
    # Two integer radial coordinates, two independent shifted Gaussian axes.
    # The rational quadratic phase contains pure and mixed terms within and
    # between both pairs of coordinates, as well as linear terms and a constant.
    period = 64
    h_max = 18
    c0, c1 = mp.mpf(2)/7, -mp.mpf(1)/5
    s0, s1 = mp.mpf(4)/5, mp.mpf(2)/3
    roots = [phase(mp.mpf(i)/37) for i in range(37)]
    axes = []
    for u, v in product(range(-7, 8), repeat=2):
        gu = mp.exp(-mp.pi * ((u-c0)/s0)**2)
        gv = mp.exp(-mp.pi * ((v-c1)/s1)**2)
        fixed = 2*u*u - 5*u*v + 3*v*v + 2*u - 9*v
        axes.append((u, v, gu * gv * roots[fixed % 37]))

    # Forward evaluations F_j on the circle |z|=exp(-pi). The x-sum is
    # evaluated on the grid, without selecting a shell or grouping by radius.
    circle = [phase(mp.mpf(j)/period) for j in range(period)]
    grid = []
    for x, y in product(range(-10, 11), repeat=2):
        h = x*x + y*y
        constant = 3*x*x - 4*x*y + 5*y*y + 8*x - 6*y + 1
        inner = mp.fsum(
            coeff * roots[(constant + (7*x+9*y)*u + (2*x-3*y)*v) % 37]
            for u, v, coeff in axes
        )
        grid.append((h, mp.exp(-mp.pi*h) * inner))
    samples = [mp.fsum(w * circle[(j*h) % period] for h, w in grid)
               for j in range(period)]

    # The comparison sum uses the original quadratic polynomial and the
    # Gaussian weight in one expression, without circular quadrature.
    shells = defaultdict(list)
    for x, y in product(range(-5, 6), repeat=2):
        h = x*x + y*y
        if h > h_max:
            continue
        for u, v in product(range(-7, 8), repeat=2):
            numerator = (3*x*x - 4*x*y + 5*y*y + 7*x*u - 3*y*v + 2*x*v
                         + 9*y*u + 2*u*u - 5*u*v + 3*v*v
                         + 8*x - 6*y + 2*u - 9*v + 1)
            square = ((u-c0)/s0)**2 + ((v-c1)/s1)**2
            shells[h].append(mp.exp(mp.pi * (-square + 2*mp.j*numerator/37)))
    exact_grid = [mp.fsum(shells[h]) for h in range(h_max+1)]
    recovered = []
    for h in range(h_max+1):
        coefficient = mp.fsum(
            value * phase(-mp.mpf(j*h)/period) for j, value in enumerate(samples)
        ) / period
        recovered.append(mp.exp(mp.pi*h) * coefficient)
        compare("radial shell", recovered[h], exact_grid[h])
        compare("integer ball", mp.fsum(recovered), mp.fsum(exact_grid[:h+1]))

    # H<T alone does not eliminate aliasing. T=4 and H=1 also pick up the
    # radii squared 5,9,... . Verify the full extra contribution and then
    # check that it would be visible if it were incorrectly set to zero.
    short = mp.exp(mp.pi) * mp.fsum(
        samples[j*(period//4)] * phase(-mp.mpf(j)/4) for j in range(4)
    ) / 4
    alias = mp.exp(mp.pi) * mp.fsum(w for h, w in grid if h > 1 and h % 4 == 1)
    compare("short-period alias formula", short - exact_grid[1], alias)
    if abs(short - exact_grid[1]) <= mp.mpf("1e-7"):
        raise AssertionError("period-4 aliasing went undetected")
    if abs(mp.exp(-mp.pi) * recovered[1] - exact_grid[1]) <= mp.mpf("0.01"):
        raise AssertionError("missing exp(pi H) went undetected")
    print(f"Period {period}, H = 0..{h_max}. Period-4 alias magnitude = {mp.nstr(abs(alias), 8)}")


def main():
    with mp.workdps(120):
        errors = defaultdict(list)
        tolerance = mp.mpf("1e-75")

        def compare(label, actual, reference):
            delta = abs(actual - reference)
            if not mp.isfinite(delta) or delta > tolerance:
                raise AssertionError(f"{label} absolute error {mp.nstr(delta, 12)}")
            errors[label].append(delta)

        check_duplication(compare)
        check_shells(compare)
        for label, values in errors.items():
            print(f"{label}: n = {len(values)}, max |error| = {mp.nstr(max(values), 7)}")
        print(f"PASS: {sum(map(len, errors.values()))} comparisons and 3 negative controls")


if __name__ == "__main__":
    main()
