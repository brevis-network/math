"""Validate and summarize the version 2 comparison without rerunning solvers."""

import argparse
import csv
from collections import defaultdict
import json
from pathlib import Path
from statistics import median

from cases import BY_KEY
from time_classical import METHODS


def require(ok, why):
    if not ok:
        raise ValueError(why)


def expected_trace(c):
    hits = [pow(c.g, i, c.p) == c.h for i in range(c.p-1)]
    lo, hi = 0, c.p-1
    trace = [[hi, sum(hits)]]
    if trace[0][1]:
        while hi-lo > 1:
            u = (lo+hi)//2
            ct = sum(hits[:u])
            trace.append([u, ct])
            if ct:
                hi = u
            else:
                lo = u
    return trace


def summary(data):
    records = defaultdict(dict)
    environments = set()
    for name in ("continuous", "continuous-controls"):
        for line in (data/(name+".jsonl")).read_text().splitlines():
            rec = json.loads(line)
            key, method, run = rec["case"], rec["algorithm"], rec["run"]
            require(key in BY_KEY, "unknown input")
            require(method in (("continuous",) if name == "continuous" else METHODS),
                    "unexpected algorithm")
            require(run not in records[key, method], f"duplicate trial {key} {method} {run}")
            require(min(rec["cpu_ns"], rec["wall_ns"]) > 0, "nonpositive duration")
            environments.add((rec["cpu"], rec["implementation"], rec["python"],
                              rec["kernel"], tuple(rec["affinity"])))
            records[key, method][run] = rec
    require(len(environments) == 1, "all comparisons must use the same environment")
    require(len(next(iter(environments))[-1]) == 1, "expected one logical CPU")
    for key, case in BY_KEY.items():
        case.check()
        batch = records[key, "continuous"]
        require(sorted(batch) == [1, 2, 3], f"incomplete solver trials for {key}")
        for rec in batch.values():
            s = rec["stats"]
            require((rec["answer"], rec["q"]) == (case.least, case.q), key)
            require(rec["trace"] == expected_trace(case), f"prefix mismatch for {key}")
            require(rec["flint"] == batch[1]["flint"] and s == batch[1]["stats"], key)
            require(s["root_evaluations"] == s["auxiliary_primes"] and
                    min(s["theta"], s["short_boxes"], s["weighted"]) > 0 and
                    not s.get("continuous_boxes", 0), f"unexpected solver branch for {key}")
            require(rec["rss_kib"] > 0 and rec["process_wall_ns"] >= rec["wall_ns"], key)
        walls = [r["wall_ns"] / 1e9 for r in batch.values()]
        cpu = [r["cpu_ns"] / 1e9 for r in batch.values()]
        row = case._asdict()
        if row["least"] is None:
            row["least"] = "none"
        row.update(prefix_s=median(walls), prefix_min_s=min(walls), prefix_max_s=max(walls),
                   prefix_cpu_s=median(cpu), peak_rss_kib=max(r["rss_kib"] for r in batch.values()),
                   theta=s["theta"], roots=s["root_evaluations"], weighted=s["weighted"])
        for method in METHODS:
            controls = records[key, method]
            require(sorted(controls) == list(range(1, 22)), f"missing controls {key} {method}")
            for i, rec in controls.items():
                require(rec["seed"] == 20261213 + 1009*(i-1), key)
                require(rec["n"] == rec["reps"] == 4096, key)
                if method == "bsgs" or case.least is None:
                    require(rec["walks"] == rec["walk_cases"] == rec["max_walks"] == 0, key)
                else:
                    require(rec["walk_cases"] == 4096 and rec["walks"] >= 4096, key)
            times = [r["wall_ns"] / (1000 * r["n"]) for r in controls.values()]
            row[method+"_us"] = median(times)
            row[method+"_min_us"] = min(times)
            row[method+"_max_us"] = max(times)
        for trial, rec in records[key, "rho-known"].items():
            other = records[key, "rho-scan"][trial]
            require(all(rec[k] == other[k] for k in ("walks", "max_walks", "walk_cases")),
                    f"walk schedule mismatch for {key}")
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=Path(__file__).with_name("results"))
    args = parser.parse_args()
    rows = list(summary(args.data))
    with (args.data / "continuous.csv").open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"Validated {3*len(rows)} solves and {21*len(METHODS)*len(rows)} control batches.")


if __name__ == "__main__":
    main()
