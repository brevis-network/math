"""Measure a single solve per fresh interpreter on the fixed toy inputs."""

import argparse
from datetime import datetime, timezone
import gc
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
from time import perf_counter_ns, process_time_ns

from cases import BY_KEY

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


def machine():
    cpu = "unspecified"
    if Path("/proc/cpuinfo").is_file():
        cpu = next((s.split(":",1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                    if s.startswith("model name")), cpu)
    return {"cpu": cpu, "affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else [],
            "python": platform.python_version(), "kernel": platform.release(),
            "implementation": platform.python_implementation()}


def once(name, case):
    import flint
    if name == "continuous":
        from continuous_prefix import ContinuousBlockLog

        def Solver(p, g, h):
            return ContinuousBlockLog(p, (0,), (g,), (h,))
    elif name == "paired":
        from paired import PairedLog as Solver
    elif name == "basic":
        from dlog import PrimeLog as Solver
    elif name == "linear":
        from linear_shell import LinearBallLog as Solver
    else:
        raise ValueError(name)
    case.check()
    record = {"algorithm": name, "case": case.key, "q": case.q, "flint": flint.__version__,
              **machine(), "utc": datetime.now(timezone.utc).isoformat(timespec="seconds")}
    gc.collect()
    tic_cpu = process_time_ns()
    tic = perf_counter_ns()
    solver = Solver(case.p, case.g, case.h)
    x = solver.solve()
    elapsed = perf_counter_ns()-tic
    cpu = process_time_ns()-tic_cpu
    if x != case.least:
        raise RuntimeError((case, x))
    if name == "paired" and not (solver.stats["short_boxes"] > 0 and
                                 solver.stats["theta"] > 0 and solver.stats["paired_boxes"] == 0):
        raise RuntimeError("branch differs from the short-box tests")
    if name == "continuous":
        s = solver.stats
        if not (s["theta"] and s["short_boxes"] and s["continuous_boxes"] == 0 and
                s["root_evaluations"] == s["auxiliary_primes"]):
            raise RuntimeError("unexpected continuous prefix path")
        for u, count in solver.trace:
            if count != sum(pow(case.g, j, case.p) == case.h for j in range(u)):
                raise RuntimeError((case, u, count))
    record.update(answer=x, wall_ns=elapsed, cpu_ns=cpu,
                  rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  stats=dict(solver.stats), trace=list(solver.trace))
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", choices=tuple(BY_KEY))
    parser.add_argument("--algorithm", choices=("continuous","paired","basic","linear"), default="continuous")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--start-run", type=int, default=1, help="first trial number for resumed measurements")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.worker:
        print(json.dumps(once(args.algorithm, BY_KEY[args.cases[0]]), sort_keys=True))
        return
    if args.runs < 1 or args.start_run < 1:
        parser.error("positive run count required")
    for run in range(args.runs):
        for key in args.cases:
            cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", "--algorithm",
                   args.algorithm, key]
            start = perf_counter_ns()
            raw = subprocess.check_output(cmd, text=True)
            total = perf_counter_ns()-start
            row = json.loads(raw)
            row.update(run=run+args.start_run, process_wall_ns=total)
            print(json.dumps(row, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
