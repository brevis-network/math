"""Compare two classical solvers on the small, fixed mathematical examples.

The group order q is an input to rho-known. rho-scan first computes it
with a tiny-field power scan. BSGS only receives the bound p-1. Nothing
from the tested lattice implementations is reused by either baseline.
"""

import argparse
from datetime import datetime, timezone
from itertools import product
import json
from math import gcd, isqrt
import os
from random import Random
from time import perf_counter_ns, process_time_ns

from cases import BY_KEY, Case
from time_solver import machine


def bsgs(p, g, h):
    """Rebuild the table each time. Keep the least baby exponent on ties."""
    bound = p-1
    m = 1 + isqrt(bound-1)
    babies = {}
    u = 1
    for i in range(m):
        babies.setdefault(u, i)
        u = (u*g) % p
    shift = pow(u, -1, p)
    y = h
    for j in range(0, bound, m):
        i = babies.get(y)
        if i is not None and j+i < bound:
            return j+i
        y = (y*shift) % p
    return None


def scan_order(p, g):
    """Extra control for these tiny primes. Cost is linear in the order."""
    u = g
    for q in range(1, p):
        if u == 1:
            return q
        u = u*g % p
    raise ValueError("base is not a unit")


def rho(p, g, h, q, rng):
    """Random three-set walks with Floyd detection. No search fallback.

    q is the actual order of g, including when it is composite. The return
    tuple includes the number of walks started. Exhaustion is an error,
    never silently treated as a nonmember.
    """
    if h == 1:
        return 0, 0
    if pow(h, q, p) != 1:
        return None, 0
    for attempts in range(1, 513):
        # Choose the partition and the starting representative anew.
        u, v = rng.randrange(1, p), rng.randrange(p)
        a, b = rng.randrange(q), rng.randrange(q)
        start = (pow(g, a, p)*pow(h, b, p) % p, a, b)

        def step(state):
            x, i, j = state
            arm = ((u*x+v) % p) % 3
            if arm == 0:
                return (x*g) % p, (i+1) % q, j
            if arm == 1:
                return (x*h) % p, i, (j+1) % q
            return x*x % p, (2*i) % q, (2*j) % q

        slow = step(start)
        fast = step(slow)
        while fast[0] != slow[0]:
            slow = step(slow)
            fast = step(step(fast))
        diff = (slow[2]-fast[2]) % q
        if gcd(diff, q) != 1:
            continue
        candidate = (fast[1]-slow[1])*pow(diff, -1, q) % q
        if pow(g, candidate, p) != h:
            raise ArithmeticError("collision did not yield a logarithm")
        return candidate, attempts
    raise ArithmeticError(("walk restart limit reached", p, g, h))


def all13():
    table = []
    for g, h in product(range(1, 13), repeat=2):
        q = scan_order(13, g)
        x = next((i for i in range(12) if pow(g, i, 13) == h), None)
        table.append(Case(13, g, h, q, x))
    return tuple(table)


def calculate(method, c, rng):
    if method == "bsgs":
        return bsgs(c.p, c.g, c.h), 0
    q = c.q if method == "rho-known" else scan_order(c.p, c.g)
    return rho(c.p, c.g, c.h, q, rng)


METHODS = ("bsgs", "rho-known", "rho-scan")


def timed(method, group, repetitions, seed):
    # Draws and all retries are inside the interval. Construct the seeded
    # generator once outside it. Validation of each output follows timing.
    rng = Random(seed)
    inputs = group * repetitions
    tic_cpu = process_time_ns()
    tic = perf_counter_ns()
    answers = [calculate(method, c, rng) for c in inputs]
    elapsed = perf_counter_ns() - tic
    cpu = process_time_ns() - tic_cpu
    for c, (x, _) in zip(inputs, answers, strict=True):
        if x != c.least:
            raise ArithmeticError((method, c, x))
    walks = [a for _, a in answers if a]
    return {"algorithm": method, "seed": seed, "reps": repetitions,
            "n": len(inputs), "wall_ns": elapsed, "cpu_ns": cpu,
            "walk_cases": len(walks), "walks": sum(walks),
            "max_walks": max(walks, default=0)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", choices=[*BY_KEY, "all13"])
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--batches", type=int, default=21)
    parser.add_argument("--batch-size", type=int, default=4096)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if min(args.batches, args.batch_size) < 1:
        parser.error("positive batch sizes required")
    info = machine()
    for key in args.cases:
        group = all13() if key=="all13" else (BY_KEY[key],)
        for c in group:
            c.check()
        reps = (args.batch_size + len(group)-1)//len(group)
        # Warm only the interpreter. Each call builds its own entire table
        # or walk, without reusing a previous answer or baby steps.
        for method in METHODS:
            timed(method, group, max(1, reps//16), 20261212)
        for j in range(args.batches):
            seed = 20261213 + 1009*j
            k = j % len(METHODS)
            for name in METHODS[k:] + METHODS[:k]:
                row = timed(name, group, reps, seed)
                row.update(info, case=key, run=j+1,
                           utc=datetime.now(timezone.utc).isoformat(timespec="seconds"))
                print(json.dumps(row, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
