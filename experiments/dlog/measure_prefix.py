"""Measure one complete prefix solve per fresh Linux interpreter.

The timer covers instance construction and the search. All checks against
independent powers of the base take place after the measured interval.
Even the small extension-field examples can take minutes.
"""

import argparse
from collections import defaultdict
import csv
from datetime import datetime, timezone
import gc
import json
import os
from pathlib import Path
import platform
import resource
from statistics import median
import subprocess
import sys
from time import perf_counter_ns, process_time_ns

import flint

from continuous_prefix import ContinuousBlockLog, accelerated_digits
from dlog import ceil_log2
from test_extension import field_power_table


CASES = {
    "3-member": (3, (0,), (2,), (2,)),
    "4-member": (2, (1, 1), (0, 1), (1, 1)),
    "4-outside": (2, (1, 1), (1, 0), (0, 1)),
    "4-identity": (2, (1, 1), (1, 0), (1, 0)),
    "5-order2": (5, (0,), (4,), (4,)),
    "7-member": (7, (0,), (2,), (4,)),
    "7-outside": (7, (0,), (2,), (3,)),
    "9-identity": (3, (2, 0), (1, 0), (1, 0)),
    "9-order4": (3, (2, 0), (0, 1), (2, 0)),
    "8-member": (2, (1, 1, 0), (0, 1, 0), (1, 0, 1)),
}


def measure(case):
    p, rule, g, h = CASES[case]
    gc.collect()
    utc = datetime.now(timezone.utc).isoformat(timespec="seconds")
    tic_cpu = process_time_ns()
    tic = perf_counter_ns()
    solver = ContinuousBlockLog(p, rule, g, h)
    answer = solver.solve()
    wall = perf_counter_ns()-tic
    cpu = process_time_ns()-tic_cpu
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    table = field_power_table(p, rule, g)
    expected = table.index(h) if h in table else None
    if answer != expected:
        raise ArithmeticError(("wrong answer", case, answer, expected))
    for u, count in solver.trace:
        if count != table[:u].count(h):
            raise ArithmeticError(("invalid prefix", case, u, count))
    s = solver.stats
    if not (s["short_boxes"] > 0 and s["theta"] > 0 and
            s["continuous_boxes"] == 0 and s["root_evaluations"] == s["auxiliary_primes"]):
        raise ArithmeticError(("unexpected evaluation path", case, dict(s)))
    processor = next((line.split(":", 1)[1].strip()
                      for line in Path("/proc/cpuinfo").read_text().splitlines()
                      if line.startswith("model name")), "unspecified")
    return dict(case=case, answer=answer, p=p, rule=rule, g=g, h=h, Q=solver.q,
                order=len(set(table)), d=solver.d, B=solver.base, trace=list(solver.trace),
                stats=dict(s), wall_ns=wall, cpu_ns=cpu, rss_kib=peak,
                utc=utc, cpu=processor, affinity=sorted(os.sched_getaffinity(0)),
                kernel=platform.release(), python=platform.python_version(),
                implementation=platform.python_implementation(), flint=flint.__version__)


def summarize(directory):
    """Validate and summarize the three archived collections."""
    records = defaultdict(list)
    filenames = ("prefix-timings.jsonl", "prefix-q8.jsonl", "prefix-q9.jsonl")
    for filename in filenames:
        for line in (directory/filename).read_text().splitlines():
            item = json.loads(line)
            records[item["case"]].append(item)
    if set(records) != set(CASES):
        raise ValueError("the recorder and the case list disagree")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("case", "Q", "d", "B", "answer", "runs", "wall_median_s",
                     "wall_min_s", "wall_max_s", "cpu_median_s", "peak_rss_kib",
                     "roots", "weighted", "short_boxes", "theta"))
    for case, (p, rule, g, h) in CASES.items():
        batch = records[case]
        runs = 1 if case in ("8-member", "9-order4") else 3
        if sorted(r["run"] for r in batch) != list(range(1, runs+1)):
            raise ValueError(("unexpected trials", case))
        powers = field_power_table(p, rule, g)
        expected = powers.index(h) if h in powers else None
        q = p**len(rule)
        n = ceil_log2(q)
        d = accelerated_digits(n)
        base = 1 << ((n+d-1)//d)
        for row in batch:
            s = row["stats"]
            if (row["p"], tuple(row["rule"]), tuple(row["g"]), tuple(row["h"])) != CASES[case]:
                raise ValueError(("unexpected input", case))
            if (row["Q"], row["d"], row["B"], row["order"], row["answer"]) != (
                    q, d, base, len(set(powers)), expected):
                raise ValueError(("invalid answer or parameters", case))
            if not row["trace"] or any(c != powers[:u].count(h) for u, c in row["trace"]):
                raise ValueError(("invalid prefix", case))
            if (row["trace"] != batch[0]["trace"] or row["affinity"] != batch[0]["affinity"]
                    or s != batch[0]["stats"] or s.get("continuous_boxes", 0)
                    or s["root_evaluations"] != s["auxiliary_primes"]
                    or min(s["short_boxes"], s["theta"], row["cpu_ns"], row["rss_kib"]) < 1
                    or not 0 < row["wall_ns"] <= row["process_wall_ns"]):
                raise ValueError(("inconsistent measurement", case))
        walls = [r["wall_ns"]/1e9 for r in batch]
        cpu = [r["cpu_ns"]/1e9 for r in batch]
        writer.writerow((case, q, d, base, "none" if expected is None else expected, runs,
                         median(walls), min(walls), max(walls), median(cpu),
                         max(r["rss_kib"] for r in batch), s["root_evaluations"], s["weighted"],
                         s["short_boxes"], s["theta"]))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cases", nargs="*", metavar="CASE", help=", ".join(CASES))
    cli.add_argument("--summarize", type=Path, metavar="DIR",
                     help="read the archived JSONL measurements and emit CSV")
    cli.add_argument("--cpu", type=int, help="pin this run to one logical CPU")
    cli.add_argument("--runs", type=int, default=1)
    cli.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.summarize is not None:
        summarize(args.summarize)
        return
    if not args.cases or any(case not in CASES for case in args.cases):
        cli.error("provide one or more case names from --help")
    if sys.platform != "linux":
        cli.error("the resource recorder expects Linux")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.runs <= 0:
        cli.error("positive trial count required")
    if args.worker:
        print(json.dumps(measure(args.cases[0]), sort_keys=True))
        return
    for trial in range(1, args.runs+1):
        for case in args.cases:
            proc = [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", case]
            start = perf_counter_ns()
            raw = subprocess.check_output(proc, text=True)
            process_wall = perf_counter_ns()-start
            record = json.loads(raw)
            record.update(run=trial, process_wall_ns=process_wall)
            print(json.dumps(record, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
