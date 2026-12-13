"""Compare the integer-ball search with literal small fields, including order search."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product

from ball import BallLog, Shape
from digit_arithmetic import trial_prime
from test_ball import literal_count, literal_lift


def inspect(args):
    p, g, h, shape = args
    test = BallLog(p, g, h, shape=shape)
    result = test.solve()
    actual = next((i for i in range(p-1) if pow(g, i, p) == h), None)
    if actual != result:
        raise AssertionError((args, result, actual))
    for C, k, N, target, count in test.trace:
        if count != literal_count(g, p, test.shape.base, C, k, N, target):
            raise AssertionError((args, C, k, N, "integer-ball count"))
        if count != -literal_lift(test, C, k, N, target) % p:
            raise AssertionError((args, C, k, N, "lift"))
    work = test.stats.copy()
    del work["largest_precision"]
    work.update(cases=1, soluble=int(result is not None), checked_balls=len(test.trace))
    return work, result, test.trace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--through", type=int, default=7)
    args = parser.parse_args()
    if args.workers < 1 or args.through < 2:
        parser.error("use --workers >= 1, --through >= 2")
    total = Counter()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for p in filter(trial_prime, range(2, args.through+1)):
            cases = ((p, g, h, None) for g, h in product(range(1, p), repeat=2))
            part = Counter()
            for work, _, _ in pool.map(inspect, cases):
                part.update(work)
            print(p, dict(sorted(part.items())), flush=True)
            total.update(part)
    print("full fields:", dict(sorted(total.items())), flush=True)
    work, answer, trace = inspect((11, 2, 6, Shape(1, 2, 2)))
    if answer != 9 or (10, 1, 1, 1, 1) not in trace:
        raise AssertionError("order test failed")
    print("order example:", answer, trace, dict(sorted(work.items())))
    print("all signed-ball checks passed")


if __name__ == "__main__":
    main()
