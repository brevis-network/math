"""Time the alternative finite-window check on all 144 unit pairs modulo 13."""

import argparse
from collections import Counter
from contextlib import redirect_stdout
from datetime import datetime, timezone
import gc
import json
import os
import resource
import sys
from time import perf_counter_ns, process_time_ns

from time_solver import machine
from time_classical import all13

import flint
from flint import arb, ctx, fmpq as Q
from audit_paired_search import BOX, PairedCertificate, check_newton, paired_weights


def emit(**row):
    print(json.dumps(row, sort_keys=True), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cpu", type=int)
    args = cli.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if not __debug__:
        raise RuntimeError("Reference checks need Python assertions enabled")
    cases = all13()
    for c in cases:
        c.check()
    tau, eps, panels, radius = 308, 256, 64, 6
    with ctx.workprec(420):
        start = perf_counter_ns()
        with redirect_stdout(sys.stderr):
            check_newton(tau, eps)
        check_ns = perf_counter_ns()-start
        stats = Counter()
        gc.collect()
        stamp = datetime.now(timezone.utc).isoformat(timespec="seconds")
        tc, t = process_time_ns(), perf_counter_ns()
        weights, err = paired_weights(BOX, stats, tau_degree=tau, epsilon_degree=eps,
                                      panels=panels, radius=radius)
        wall, cpu = perf_counter_ns()-t, process_time_ns()-tc
        if not err < Q(1, 10**11):
            raise ArithmeticError("Unverified weight array")
        emit(kind="weights", wall_ns=wall, cpu_ns=cpu, stats=dict(stats),
             utc=stamp, **machine(), flint=flint.__version__, check_newton_ns=check_ns,
             tau=tau, eps=eps, panels=panels, radius=radius, precision=ctx.prec,
             l1_upper=err.str(12), rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        checks = Counter()
        worst = arb(0)
        for case in cases:
            tc, t = process_time_ns(), perf_counter_ns()
            task = PairedCertificate(case.g, case.h, weights, err)
            x = task.solve()
            dt, dc = perf_counter_ns()-t, process_time_ns()-tc
            verify = perf_counter_ns()
            task.compare(x)
            if x != case.least:
                raise ValueError((case, x))
            comparison_ns = perf_counter_ns()-verify
            for key in ("queries", "frequencies", "theta", "weighted"):
                checks[key] += task.stats[key]
            checks["cases"] += 1
            checks["soluble"] += int(x is not None)
            checks["nontrivial_balls"] += len(task.trace)
            checks["negative_witness"] += sum(k is not None and k < 0 for _, _, k in task.signed)
            worst = max(worst, task.worst)
            checks["solve_ns"] += dt
            checks["compare_ns"] += comparison_ns
            emit(kind="solve", case=case.key, q=case.q, answer=x, stats=dict(task.stats),
                 wall_ns=dt, cpu_ns=dc, compare_ns=comparison_ns, absolute_bound=task.worst.str(12))
        if checks["cases"] != 144 or checks["soluble"] != 77:
            raise ValueError(checks)
        emit(kind="aggregate", totals=dict(checks), absolute_bound=worst.str(12),
             weights_and_solve_ns=wall+checks["solve_ns"],
             rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
