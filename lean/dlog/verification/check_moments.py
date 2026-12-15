"""Compare the Lean matrix and Python vector recurrences row by row.

Run with lake env python3 -B verification/check_moments.py in lean/dlog.
This optional cross-check uses the same python-flint dependency as the
numerical experiments. Both implementations compute their own modulus.
"""

from itertools import islice
from pathlib import Path
import subprocess
import sys

from flint import fmpq as Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "experiments" / "dlog"))

from accelerated import Leaf, leaves
from audit_mixed import minimum_energy
from audit_moments import center, example
from continuous_prefix import axis_choices, continuous_axes, subdivide
from dlog import Precision
from modular_faces import integrate_scaled, moment_rows


def inputs():
    # Interior minimum, right endpoint, and an affine energy with zero curvature.
    for a, b, c, d, e, f, s in ((3, -2, 4, 0, 3, 3, Q(-257, 16)),
                                (1, -2, 5, 1, 0, 0, 0),
                                (0, -1, 4, 0, 0, 0, Q(4, 3))):
        real = ((-c, -b, -d), (-b, -a, -e), (-d, -e, -f))
        imag = ((0, s, 0), (s, 0, 0), (0, 0, 0))
        yield 5, Leaf(1, Q(1), Q(0), tuple(tuple(map(Q, row)) for row in real), imag)

    # Genuine shifted cells with both partial Poisson splits, both phase
    # orientations, and the coarse interval in the large example.
    for large, levels in ((False, (6, 9)), (True, (0, 31))):
        length, alpha, beta, b = example(large)
        params = Precision(b, 2)
        y = next(axis_choices((1, 2), params))
        for level in levels:
            choices = continuous_axes(0, length, params)
            first = max(0, 1+4*(level-1))
            for x in islice(choices, first, first+(2 if level else 1)):
                cell = next(islice(subdivide((x, y), params), int(x.fine), None))
                candidates = leaves(((alpha,),), (beta,), cell, 16)
                yield 4, min(candidates, key=minimum_energy)


def request(n, term):
    r = term.real
    a, b, c = -r[1][1], -r[0][1], -r[0][0]
    d, e, f = (-x for x in r[2]) if len(r) == 3 else (Q(0),)*3
    s = Q(term.imag[0][1])
    data = " ".join(f"{x.p}/{x.q}" for x in (a, b, c, d, e, f, s))
    return f"{n} {data}"


def reference(n, term):
    k, _, negative = center(term, minimum_energy(term))
    a, b = -term.real[1][1], -term.real[0][1]
    t = max(Q(0), min(Q(1), -b/a)) if a else Q(int(b < 0))
    result = [t, k.low, k.high, k.center, k.radius2]
    rows = list(moment_rows(k.real, k.imag, n))
    for j, (index, x, y, den) in enumerate(reversed(rows)):
        if index != j:
            raise ArithmeticError("incorrect row order")
        result.extend([Q(x, den), Q(-y if negative else y, den)])
    x, y = integrate_scaled(k.real, k.imag, n, Q(-5, 24))
    result.extend([x, -y if negative else y])
    return result


def main():
    cases = list(inputs())
    source = "".join(request(*case)+"\n" for case in cases)
    result = subprocess.run(
        ["lean", "-DwarningAsError=true", "--run", "verification/Moments.lean"],
        cwd=HERE.parent, input=source, text=True, capture_output=True)
    if result.returncode:
        raise SystemExit(result.stdout+result.stderr)
    lines = result.stdout.splitlines()
    for i, (case, line) in enumerate(zip(cases, lines, strict=True)):
        expected = reference(*case)
        actual = list(map(Q, line.split()))
        if actual != expected:
            raise ArithmeticError(("Lean/Python difference", i, request(*case), expected, actual))
    print(f"Matched {len(cases)} cells and {sum(n+1 for n, _ in cases)} complex moments exactly.")
    print("All minimizers, energy endpoints, centers and squared radii agree.")
    print("The exact binary splits at -5/24 also agree.")


if __name__ == "__main__":
    main()
