"""Test adaptive Hermite recovery on the measured six-digit sample.

Use '--all' to test all projected exponent classes via the 2,753 orbits.
The optional '--jobs' limit only affects the exhaustive run.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
from math import gcd
from time import monotonic

from hecke_hermite_decode import decode
from hecke_hermite_run import check_inputs, reconstruct, source


def all_classes(data, jobs):
    field, _, L, targets, _ = check_inputs(data)
    q = data["q"]
    elements = sorted({sign * pow(q, j, L) % L for sign in (1, -1) for j in range(3)})
    assert len(elements) == 6
    assert all(gcd(a-1, L) == 1 for a in elements if a != 1)
    representatives = [j for j in range(L) if j == min(j*a % L for a in elements)]
    assert len(representatives) == 2753 and representatives[:2] == [0, 1]
    inputs = [field.power(targets[0], j) for j in representatives]
    print(f"Testing {len(inputs)} adaptive queries in {jobs} jobs", flush=True)

    def part(values):
        return decode(dict(data, targets=values), adaptive=True)

    width = (len(inputs) + jobs - 1) // jobs
    groups = [inputs[i:i+width] for i in range(0, len(inputs), width)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        outputs = [x for batch in pool.map(part, groups) for x in batch]
    stride = (field.size-1) // L
    assert len(outputs) == len(inputs) and all(v % stride == 0 for v in outputs)
    unit = pow(outputs[1] // stride, -1, L)
    covered = set()
    for x, raw in zip(representatives, outputs):
        # Raising to q permutes conjugate factors, queries and shifts.
        # The decoder explicitly tests the inverse of a table if both
        # signs have the same initial minimum degree.
        for a in elements:
            assert raw // stride * unit * a % L == x * a % L
            covered.add(x * a % L)
    assert len(covered) == L
    print(f"Verified {len(outputs)} orbits covering {len(covered)} classes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 17))
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    data = json.loads(source.read_text())
    start = monotonic()
    result = reconstruct(data, verbose=args.verbose, decoder=partial(decode, adaptive=True))
    print("Adaptive logarithms", result["logs"], flush=True)
    print("Verified ordered pairs", result["solvable"], "solutions and",
          result["impossible"], "non-membership witnesses", flush=True)
    if args.all:
        all_classes(data, args.jobs)
    print("Elapsed seconds", round(monotonic()-start, 2))


if __name__ == "__main__":
    main()
