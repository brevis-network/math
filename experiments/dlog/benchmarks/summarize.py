"""Audit the timing records and regenerate the CSV summaries."""

import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
from statistics import mean, median

from cases import BY_KEY
from time_classical import METHODS, all13

DATA = Path(__file__).resolve().parent / "results"


def read_json(name):
    return [json.loads(l) for l in (DATA/name).read_text().splitlines()]


def check(ok, context):
    if not ok:
        raise ValueError(context)


def save(name, rows):
    with (DATA/name).open("w", newline="") as target:
        out = csv.DictWriter(target, fieldnames=list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def controls():
    times = defaultdict(lambda: defaultdict(list))
    counts = {}
    source = read_json("classical.jsonl") + read_json("classical13.jsonl")
    for r in source:
        key, name, run = r["case"], r["algorithm"], r["run"]
        check(key in BY_KEY or key == "all13", key)
        check(r["n"] == (4176 if key == "all13" else 4096), r)
        check(r["n"] == r["reps"] * (144 if key == "all13" else 1), r)
        check(r["seed"] == 20261213 + 1009*(run-1), r)
        check(name in METHODS and 1 <= run <= 21, r)
        check((key, name, run) not in counts, r)
        counts[key, name, run] = (r["walk_cases"], r["walks"], r["max_walks"])
        times[key][name].append(r["wall_ns"]/r["n"]/1000)
    check(set(times) == set(BY_KEY) | {"all13"}, "missing control case")
    for key in times:
        for method in METHODS:
            check(len(times[key][method]) == 21, (key, method))
        for t in range(1, 22):
            check(counts[key, "rho-known", t] == counts[key, "rho-scan", t], key)
        if key != "all13" and BY_KEY[key].least is None:
            check(sum(counts[key, "rho-known", t][0] for t in range(1, 22)) == 0, key)
    return times


def check_execution():
    def group(file):
        return {(row["cpu"], row["kernel"], row["python"], tuple(row["affinity"]))
                for row in read_json(file+".jsonl") if "cpu" in row}
    common = group("paired")
    check(len(common) == 1 and common == group("basic") == group("classical"),
          "matched runs have differing environments")
    check(group("classical13") == group("certificate13") and len(group("classical13")) == 1,
          "p=13 and its control should share an environment")
    check({t[:3] for t in common} == {t[:3] for t in group("certificate13")},
          "inconsistent Python or CPU")
    check(not any("sorryAx" in line for line in (DATA/"check-lean.txt").read_text().splitlines()),
          "placeholder in Lean audit")
    check("replaying Branch" in (DATA/"check-lean.txt").read_text(), "missing Lean replay")


def project(method):
    groups = defaultdict(list)
    for row in read_json(method+".jsonl"):
        key = row["case"]
        c = BY_KEY[key]
        c.check()
        check((row["algorithm"], row["answer"], row["q"]) == (method, c.least, c.q), row)
        check(0 < row["wall_ns"] <= row["process_wall_ns"] and row["cpu_ns"] > 0, row)
        if method == "paired":
            stats = row["stats"]
            check(stats.get("short_boxes", 0) == stats["frequencies"] > 0, row)
            check(not stats.get("paired_boxes") and stats["theta"] > 0, row)
        groups[key].append(row)
    output = {}
    for key, records in groups.items():
        check(sorted(r["run"] for r in records) == [1, 2, 3], key)
        for r in records:
            check(r["trace"] == records[0]["trace"], key)
            check(r["stats"]["theta"] == records[0]["stats"]["theta"], key)
        t = [r["wall_ns"] / 1e9 for r in records]
        output[key] = {method+"_s": median(t), method+"_min_s": min(t), method+"_max_s": max(t),
                       method+"_process_s": median(r["process_wall_ns"] for r in records)/1e9,
                       method+"_cpu_s": median(r["cpu_ns"] for r in records)/1e9,
                       method+"_theta": records[0]["stats"]["theta"]}
    return output


def profile(paired):
    summary = []
    for item in read_json("profile.jsonl"):
        key = item["case"]
        ns, costs = item["wall_ns"], item["components_ns"]
        check(item["answer"] == BY_KEY[key].least, key)
        check(item["calls"]["theta_interval"] == paired[key]["paired_theta"], key)
        check(item["remainder_ns"] >= 0 and sum(costs.values()) + item["remainder_ns"] == ns, key)
        theta = costs["theta_interval"] + costs.get("theta_fixed", 0)
        check(theta/ns == item["theta_fraction"], key)
        summary.append(dict(case=key, elapsed_s=ns/1e9, theta_s=theta/1e9,
                            theta_percent=100*theta/ns, theta_calls=item["calls"]["theta_interval"]))
    check([r["case"] for r in summary] == ["7-2-4", "11-2-7", "23-2-12"], "profile coverage")
    save("profile.csv", summary)


def tight(control):
    header, *body, footer = read_json("certificate13.jsonl")
    check(header["kind"] == "weights" and header["stats"]["support"] == 1360, header)
    check((header["tau"],header["eps"],header["panels"],header["radius"]) == (308,256,64,6), header)
    alltimes = []
    totals = Counter()
    for c, row in zip(all13(), body, strict=True):
        c.check()
        check((row["case"], row["answer"], row["q"]) == (c.key, c.least, c.q), row)
        alltimes.append(row["wall_ns"]/1e9)
        for k in ("theta", "weighted", "frequencies", "queries"):
            totals[k] += row["stats"][k]
    check(footer["kind"] == "aggregate", footer)
    check(sum(r["compare_ns"] for r in body) == footer["totals"]["compare_ns"], footer)
    check((totals["theta"], totals["weighted"], totals["frequencies"], totals["queries"]) ==
          (37384, 9844, 139444, 1095), totals)
    check(all(totals[k] == footer["totals"][k] for k in totals), footer)
    check(sum(r["wall_ns"] for r in body) == footer["totals"]["solve_ns"], footer)
    check(footer["totals"]["cases"] == len(body) == 144, footer)
    check(footer["totals"]["soluble"] == 77 and footer["totals"]["nontrivial_balls"] == 829, footer)
    check(footer["weights_and_solve_ns"] == header["wall_ns"] + footer["totals"]["solve_ns"], footer)
    out = {"cases":len(body), "weight_setup_s":header["wall_ns"]/1e9,
           "solve_total_s":footer["totals"]["solve_ns"]/1e9,
           "combined_s":footer["weights_and_solve_ns"]/1e9,
           "solve_mean_s":mean(alltimes), "solve_median_s":median(alltimes),
           "amortized_mean_s":footer["weights_and_solve_ns"]/1e9/len(body),
           "compare_s":footer["totals"]["compare_ns"]/1e9,
           **{method+"_batch_mean_us":median(control[method]) for method in METHODS}}
    save("all13.csv", [out])
    print("Whole field (p=13)", out)


def lean():
    observed = defaultdict(list)
    for name, branch, batches, repetitions in (("prefix","prefix",9,256), ("rank1","rank1",1,1)):
        with (DATA/("lean-"+name+".csv")).open() as raw:
            for r in csv.DictReader(raw):
                key = "-".join(r[k] for k in ("p","g","h"))
                expected = BY_KEY[key].least
                check(r["answer"] == ("none" if expected is None else str(expected)), r)
                check(r["branch"] == branch and int(r["reps"]) == repetitions, r)
                check(int(r["batch"]) == 1+len(observed[branch,key]), r)
                check(int(r["wall_ns"]) > 0, r)
                observed[branch,key].append(int(r["wall_ns"])/repetitions/1e3)
        cases = set(BY_KEY) if branch == "prefix" else {"5-2-4"}
        check({key for b,key in observed if b == branch} == cases, name)
        for key in cases:
            check(len(observed[branch,key]) == batches, key)
    summary = [dict(branch=b, case=k, median_us=median(t), min_us=min(t), max_us=max(t))
               for (b,k),t in observed.items()]
    save("lean.csv", summary)
    return {k:median(t) for (b,k),t in observed.items() if b == "prefix"}


def lean_controls():
    samples = defaultdict(list)
    walks = {}
    names = ("prefix", *METHODS)
    with (DATA/"lean-controls.csv").open() as raw:
        for r in csv.DictReader(raw):
            k = "-".join(r[t] for t in ("p", "g", "h"))
            expected = BY_KEY[k].least
            check(r["answer"] == ("none" if expected is None else str(expected)), r)
            name, batch, reps = r["branch"], int(r["batch"]), int(r["reps"])
            check(name in names and batch == 1 + len(samples[k, name]) and reps == 256, r)
            check(int(r["wall_ns"]) > 0, r)
            samples[k,name].append(int(r["wall_ns"]) / reps / 1e3)
            walks[k,name,batch] = int(r["walks"])
    rows = []
    for k, c in BY_KEY.items():
        row = dict(c._asdict())
        row["least"] = "none" if c.least is None else c.least
        for name in names:
            values = samples[k,name]
            check(len(values) == 12, (k,name))
            row[name+"_us"] = median(values)
        for i in range(1,13):
            check(walks[k,"rho-known",i] == walks[k,"rho-scan",i], (k,i))
            check((walks[k,"rho-known",i] == 0) == (c.least is None), (k,i))
        rows.append(row)
    save("lean-matched.csv",rows)


def main():
    global DATA
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=DATA)
    DATA = parser.parse_args().data
    check_execution()
    baselines = controls()
    paired = project("paired")
    basic = project("basic")
    lean_us = lean()
    lean_controls()
    check(set(paired) == set(basic) == set(BY_KEY), "missing cold case")
    records = []
    for key in BY_KEY:
        entry = paired[key]
        c = BY_KEY[key]
        row = dict(c._asdict(), **entry, **basic[key], lean_prefix_us=lean_us[key])
        row["least"] = "none" if c.least is None else c.least
        for method in METHODS:
            times = baselines[key][method]
            row[method+"_us"] = median(times)
            row[method+"_min_us"], row[method+"_max_us"] = min(times), max(times)
            row["paired_over_"+method] = entry["paired_s"] * 1e6 / median(times)
        records.append(row)
        print(key, "%.6f seconds" % row["paired_s"], "controls (us)",
              [round(row[m+"_us"], 4) for m in METHODS])
    save("matched.csv", records)
    profile(paired)
    tight(baselines["all13"])


if __name__ == "__main__":
    main()
