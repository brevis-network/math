"""Check the geometry-dependent schedule and the Lean example outputs.

All test lattices below have rank one or two. Their columns are listed
as rows here, in the same convention as duplication.py. Lean stores the
same basis vectors as columns. The last pair on each line of LEAN_CASES
is the result rounded to the displayed grid in ../../lean/dlog/Examples.lean.
"""

from itertools import product
from random import Random

from flint import acb, arb, ctx, fmpq as Q

from duplication import dot, orbit, theta_fixed, theta_interval


LEAN_CASES = (
    ("cancel", ((2,),), (1,), (Q(1, 4),), 36, (0, 0)),
    ("phase", ((2,),), (Q(1, 2),), (Q(1, 8),), 36, (28969226932, 11936115710)),
    ("skew", ((1, 0), (Q(1, 2), 1)), (Q(1, 3), Q(-1, 2)),
     (Q(1, 5), Q(1, 6)), 18, (195257, 8611)),
    ("normal", ((6, 8),), (1, Q(-3, 4)), (Q(1, 5), Q(1, 3)), 32,
     (30152834, -9797250)),
    ("sqrt2", ((1, 1),), (0, Q(1, 2)), (Q(1, 8), Q(-1, 4)), 16, (22420, -21131)),
)


def translate(rows, shift, z):
    return tuple(shift[j] + sum(v*row[j] for v, row in zip(z, rows, strict=True))
                 for j in range(len(shift)))


def literal(rows, shift, xi):
    """Independent finite sum and a tail enclosure for the cases used here.

    For ||z||_infty=m the input columns give ||Fz||_infty >= m/2.
    The translations have norm at most one in the infinity norm. At m>=21
    the majorant (2*m+1)^2 exp(-pi*(m/2-1)^2) has ratio <1/2 and first
    term <2^-390. Both omitted components are bounded by 2^-380.
    """
    v = acb(0)
    for z in product(range(-20, 21), repeat=len(rows)):
        y = translate(rows, shift, z)
        v += (-arb.pi()*arb(dot(y, y))).exp()*acb(2*dot(y, xi)).exp_pi_i()
    eps = arb(0, Q(1, 1 << 380))
    return v + acb(eps, eps)


def check_results(verbose):
    with ctx.workprec(280):
        for name, rows, shift, xi, t, pair in LEAN_CASES:
            ref = literal(rows, shift, xi)
            distance = abs(ref*(1 << t) - acb(*pair))
            assert distance < 1, (name, distance)
            fixed = theta_fixed(rows, shift, xi, 96, tight=True)
            enclosure = theta_interval(rows, shift, xi, 120, tight=True)
            assert abs(ref*(1 << 96)-acb(*fixed)) < 1
            assert enclosure.overlaps(ref)
            if verbose:
                print(f"{name}: {t} bits, Lean numerators {pair}, "
                      f"distance in grid units {distance.str(11)}")


def gap_check(trials=96):
    rng = Random(947)
    ties = 0
    for _ in range(trials):
        # These triangular bases and bounded shifts keep both of the
        # first two distinct energies inside the box used below.
        rows = ((1, 0), (Q(rng.randrange(-4, 5), 4), 1))
        shift = tuple(Q(rng.randrange(-4, 5), 4) for _ in range(2))
        normal = orbit(rows, shift)
        tight = orbit(rows, shift, tight=True)
        assert normal.levels == tight.levels
        assert normal.mass_bits >= tight.mass_bits
        assert all(a <= b for a, b in zip(tight.schedule(96), normal.schedule(96)))
        gaps = []
        q2 = tight.denominator**2
        for i, state in enumerate(tight.levels):
            offset = translate(rows, shift if i >= 4 else (0, 0), (Q(i & 1, 2), Q((i >> 1) & 1, 2)))
            energies = []
            for z in product(range(-5, 6), repeat=2):
                v = translate(rows, offset, z)
                energies.append(dot(v, v)*q2)
            lo, second = sorted(set(energies))[:2]
            assert lo == state.delta
            assert energies.count(lo) == len(state.points)
            ties += int(len(state.points) > 1)
            gaps.append(second - lo)
        assert tight.gap == min(gaps)
    return ties


def height_check(t=96):
    # Perturb the scale by three units in the 80th binary place, while
    # keeping all half-shift classes a fixed distance from an extra tie.
    s = 1 << 80
    rows = ((Q(s+3, s),),)
    shift = (rows[0][0]/3,)
    xi = (Q(1, 5),)
    old = orbit(rows, shift).schedule(t)
    new = orbit(rows, shift, tight=True).schedule(t)
    assert old[0] > 150 and new[0] < 20 and new[1] < 500
    with ctx.workprec(280):
        v = theta_fixed(rows, shift, xi, t, tight=True)
        assert abs(literal(rows, shift, xi)*(1 << t)-acb(*v)) < 1
    return old, new


if __name__ == "__main__":
    check_results(True)
    print("96 skew bases and shifts, tied sites", gap_check())
    print("High-denominator test, (depth, bits) before and after", height_check())
    print("All geometric schedule checks passed")
