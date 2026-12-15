"""Exercise modular quadrature inside weighted inversion and prefix search.

One 257-by-1 box uses the usual long-axis threshold. The small-field
experiment deliberately promotes a two-point digit to a moving axis.
It fixes the short filter digits, reduces the remaining phase to rank one
and caches these small audit instances. No numerical result is supplied
by the independent residue or power-table checks.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from itertools import product

from flint import acb, arb, ctx, fmpq as Q

from audit_moments import evaluate, midpoint_numerator
from continuous_prefix import ContinuousBlockLog
from digit_arithmetic import Lift
from dlog import ceil_log2, fixed_box, positive_log_table, prime_residue
from test_extension import field_power_table, literal_scalar, units
from theta_lattice import fractional


def dyadic(value, grid, target):
    """Check the complex distance from the entire ball to the returned point."""
    scale = 1 << grid
    pair = tuple(midpoint_numerator(v, grid) for v in (value.real, value.imag))
    point = acb(*(Q(x, scale) for x in pair))
    if not abs(value-point) < Q(1, 1 << target):
        raise ArithmeticError("the box cannot be certified at the requested precision")
    return pair


def weighted(jobs=1):
    """Evaluate t=1,2,3 and their conjugates through the solver's inversion."""
    length, n, r = 257, 11, 7
    data, boxes = Lift(((3,),), (2,)), (((0, length), (1, 2)),)
    stats = Counter()

    def mixed(matrix, linear, box, params, counts):
        if box != boxes[0] or length <= params.first:
            raise ArithmeticError("expected a long side and a singleton")
        alpha, beta = matrix[0][0], linear[0]
        value, work, _ = evaluate(length, alpha, beta, params.b, jobs)
        with ctx.workprec(20*params.b+192):
            result = dyadic(value, 110*params.lam, 20*params.b)
            ref = sum(acb(2*(alpha*x+beta)).exp_pi_i() for x in range(length))
            if not value.contains(ref) or not abs(value-ref) < Q(1, 1 << (20*params.b)):
                raise ArithmeticError("positive transform differs from direct summation")
        counts["frequencies"] += 1
        for key in ("subboxes", "kernels", "moments"):
            counts[key] += work[key]
        return result

    result = prime_residue(n, data, boxes, r, stats, box_evaluator=mixed)
    direct = sum(2*pow(3, x, r) % r for x in range(length))
    if (result != direct % r or stats["weighted"] != 1 or stats["frequencies"] != 3):
        raise ArithmeticError("weighted inversion mismatch")
    print("length", length, "auxiliary prime", r, "direct weight sum", direct,
          "recovered residue", result)
    print("weighted checks", dict(sorted(stats.items())), flush=True)
    return result


def canonical(alpha):
    """On integer points, slopes a and -a give conjugate sums."""
    reduced = fractional(alpha)
    return min(reduced, 1-reduced), reduced > Q(1, 2)


def moving_slices(matrix, linear, box):
    """Separate the constant phase of each slice from the varying x[0]."""
    d = len(linear)
    if box[0] != (0, 2) or any(hi-lo != 1 for lo, hi in box[1:d]):
        raise ValueError("the small-field check requires exactly one two-point x digit")
    for y in product(*(range(lo, hi) for lo, hi in box[d:])):
        a = tuple(sum(c*t for c, t in zip(row, y, strict=True)) for row in matrix)
        phase = sum(c*t for c, t in zip(linear, y, strict=True))
        phase += sum(c*lo for c, (lo, _) in zip(a, box[:d], strict=True))
        yield a[0], fractional(Q(phase))


def forced_sum(key):
    """The only two-point base sums in the cache are computed by face recursion."""
    b, alpha = key
    value, stats, _ = evaluate(2, alpha, Q(0), b, force=True)
    with ctx.workprec(20*b+128):
        pair = dyadic(value, 20*b+16, 20*b+16)
        ref = 1+acb(2*alpha).exp_pi_i()
        if not value.contains(ref):
            raise ArithmeticError(("two-point sum mismatch", key))
    return pair, stats


class ForcedBoxes:
    """Share checked, phase-independent sums across a finite audit suite."""

    def __init__(self, pool):
        self.pool = pool
        self.cache = {}
        self.work = Counter()

    def prepare(self, n, point, boxes, r):
        # Plan independent slopes for this prime only. The actual box
        # callback below gets the full phase data from prime_residue.
        _, logs = positive_log_table(r, point.bases())
        matrix, linear = point.logs_mod(r, logs)
        b = n+ceil_log2(r)
        keys = set()
        for box in boxes:
            if box[0] == (0, 2):
                for a, _ in moving_slices(matrix, linear, box):
                    for t in range(1, (r+1)//2):
                        keys.add((b, canonical(Q(t*a, r-1))[0]))
        missing = sorted(keys.difference(self.cache))
        run = self.pool.map if self.pool else map
        for key, (pair, counts) in zip(missing, run(forced_sum, missing), strict=True):
            self.cache[key] = pair
            for name in ("subboxes", "integrated", "kernels", "moments"):
                self.work[name] += counts[name]

    def box(self, matrix, linear, box, params, stats):
        if box[0][1]-box[0][0] == 1:
            stats["fixed_boxes"] += 1
            return fixed_box(matrix, linear, box, params, stats)
        stats["moving_boxes"] += 1
        b = params.b
        with ctx.workprec(20*b+128):
            unit = Q(1, 1 << (20*b+16))
            error = arb(0, unit)
            value = acb(0)
            for alpha, phase in moving_slices(matrix, linear, box):
                slope, conjugate = canonical(alpha)
                x, y = self.cache[b, slope]
                part = acb(x*unit, y*unit)+acb(error, error)
                value += acb(2*phase).exp_pi_i()*(part.conjugate() if conjugate else part)
                stats["moving_slices"] += 1
            return dyadic(value, 110*params.lam, 20*b)

    def scalar(self, n, point, boxes, r, stats):
        self.prepare(n, point, boxes, r)
        result = prime_residue(n, point, boxes, r, stats, box_evaluator=self.box)
        if result != literal_scalar(n, point, boxes, r, stats):
            raise ArithmeticError("inconsistent scalar residue before CRT")
        stats["checked_residues"] += 1
        return result


def check_field(p, rule, jobs=1):
    q = p**len(rule)
    entries = units(p, rule)
    totals = Counter()
    with (ProcessPoolExecutor(max_workers=jobs) if jobs > 1 else nullcontext()) as pool:
        boxes = ForcedBoxes(pool)
        for g, h in product(entries, repeat=2):
            solver = ContinuousBlockLog(p, rule, g, h, scalar=boxes.scalar)
            powers = field_power_table(p, rule, g)
            expected = powers.index(h) if h in powers else None
            result = solver.solve()
            if (result != expected or not solver.stats["moving_boxes"] or
                    any(c != powers[:u].count(h) for u, c in solver.trace)):
                raise ArithmeticError(("incorrect search", q, g, h, result))
            totals["cases"] += 1
            totals["soluble"] += result is not None
            for u in range(q):
                value = solver.prefix(u)
                if value != powers[:u].count(h):
                    raise ArithmeticError(("incorrect prefix", q, g, h, u, value))
                totals["nonempty_prefixes"] += u > 0
                totals["positive_multiple_of_p"] += value > 0 and value % p == 0
            for key in ("root_evaluations", "checked_residues", "weighted",
                        "fixed_boxes", "moving_boxes", "moving_slices"):
                totals[key] += solver.stats[key]
        if (totals["root_evaluations"] != totals["checked_residues"] or
                totals["cases"] != (q-1)**2 or totals["nonempty_prefixes"] != (q-1)**3):
            raise ArithmeticError("incomplete field coverage")
        totals.update(boxes.work)
        totals["distinct_sums"] = len(boxes.cache)
    print("forced two-point axis", q, dict(sorted(totals.items())), flush=True)
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--fields", type=int, choices=(3, 4), nargs="+")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not args.fields:
        weighted(args.jobs)
    for q in args.fields or ():
        p, rule = (3, (0,)) if q == 3 else (2, (1, 1))
        check_field(p, rule, args.jobs)
