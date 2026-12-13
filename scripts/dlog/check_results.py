"""Reconstruct the timing tables and iteration counts without running benchmarks."""

from ast import literal_eval
import csv
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .build_paper import PAPER
else:
    from build_paper import PAPER

HERE = Path(__file__).resolve().parent
BENCH = HERE.parents[1] / "experiments" / HERE.name / "benchmarks"
DATA = BENCH / "results"
RECORDS = BENCH.parent / "verification"
REPORTS = ("continuous.csv", "matched.csv", "profile.csv", "all13.csv", "lean.csv",
           "lean-matched.csv")


def check_comparison_table():
    """Check the printed values and least solutions in both reports."""
    tex = (PAPER / "build" / "evidence.tex").read_text()
    guide = (BENCH / "README.md").read_text()
    printed, markdown = [], []
    with (DATA / "continuous.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            values = [row[k] for k in ("p", "g", "h", "q", "least")]
            values += [f"{float(row[k]):.3f}" for k in
                       ("prefix_s", "bsgs_us", "rho-known_us", "rho-scan_us")]
            markdown.append("| " + " | ".join(values + [f"{int(row['theta']):,}"]) + " |")
            if values[4] == "none":
                values[4] = r"$\bot$"
            printed.append(" & ".join(values) + r" \\")
    if len(printed) != 9 or "\n".join(printed) not in tex or "\n".join(markdown) not in guide:
        raise SystemExit("Comparison table differs from the recorded medians.")
    print("The nine rows of the paper and the benchmark guide match continuous.csv.")


def check_storage_table():
    """Match the two series separately, using peak RSS across the same trials."""
    tex = (PAPER / "build" / "evidence.tex").read_text()
    with (RECORDS / "prefix-summary.csv").open(newline="") as stream:
        fields = {row["case"]: row for row in csv.DictReader(stream)}
    with (DATA / "continuous.csv").open(newline="") as stream:
        primes = {(row["p"], row["g"], row["h"]): row for row in csv.DictReader(stream)}
    lines = []
    for key, target in (("4-member", "Y+1"), ("8-member", "Y^2+1"), ("9-order4", "2")):
        row = fields[key]
        lines.append((row["Q"], "Y", target, row["runs"], row))
    for h in ("12", "9"):
        lines.append(("23", "2", h, "3", primes["23", "2", h]))
    table = []
    for q, g, h, runs, row in lines:
        cells = [q, f"${g}$", f"${h}$", runs]
        cells += [f"{int(row[k]):,}" for k in ("roots", "theta", "peak_rss_kib")]
        table.append(" & ".join(cells) + r" \\")
    if "\n".join(table) not in tex:
        raise SystemExit("Operation counts or recorded memory differ from the paper.")
    print("The paper's five rows of operation counts and peak RSS match the records.")


def check_prefix_records():
    summary = subprocess.check_output(
        [sys.executable, "-B", "measure_prefix.py", "--summarize", str(RECORDS)],
        cwd=BENCH.parent)
    if summary != (RECORDS / "prefix-summary.csv").read_bytes():
        raise SystemExit("Field measurements differ from prefix-summary.csv.")
    lines = (RECORDS / "prefix-audit.txt").read_text().splitlines()
    schedule = subprocess.check_output([sys.executable, "-B", "audit_prefix.py", "--schedule"],
                                       cwd=BENCH.parent, text=True).strip()
    if schedule != lines[0]:
        raise SystemExit("The retained cell count differs from the archive.")
    fields = (2, 3, 4, 5, 7, 8, 9, 11, 13)
    if len(lines) != len(fields) + 1:
        raise SystemExit("Unexpected number of field transcripts.")
    totals = dict(cases=0, prefixes=0, soluble=0, positive_multiple_of_p=0)
    for q, line in zip(fields, lines[1:]):
        prefix = f"Literal scalar check {q} "
        row = literal_eval(line.removeprefix(prefix))
        if not line.startswith(prefix) or (row["cases"], row["prefixes"]) != (
                (q-1)**2, (q-1)**3):
            raise SystemExit(f"Incorrect field or prefix coverage for Q={q}.")
        for key in totals:
            totals[key] += row[key]
    if totals != dict(cases=423, prefixes=3899, soluble=269, positive_multiple_of_p=10):
        raise SystemExit(f"Unexpected aggregate counts: {totals}")
    print("Field timing summaries, the joint grid count and transcript totals agree.")


def main():
    check_prefix_records()
    with TemporaryDirectory(prefix="dlog-tables-") as tmp:
        data = Path(tmp) / "results"
        shutil.copytree(DATA, data)
        for name in REPORTS:
            (data / name).unlink()
        for script in ("summarize_continuous.py", "summarize.py"):
            subprocess.run([sys.executable, "-B", script, "--data", str(data)], check=True,
                           cwd=BENCH, stdout=None if script == "summarize_continuous.py"
                           else subprocess.DEVNULL)
        for name in REPORTS:
            if (data / name).read_bytes() != (DATA / name).read_bytes():
                raise SystemExit(f"Summary differs from the archive: {name}")
            print(f"{name} matches the archive")
    check_comparison_table()
    check_storage_table()
    iterations = subprocess.check_output([sys.executable, "-B", "long_plan.py"], cwd=BENCH)
    if json.loads(iterations) != json.loads((DATA / "long-plan.json").read_bytes()):
        raise SystemExit("The quadrature call count differs from the archive.")
    print("The quadrature call count matches the archive.")


if __name__ == "__main__":
    main()
