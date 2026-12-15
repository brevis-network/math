"""Check the paper's numerical tables against the recorded experiments."""

from ast import literal_eval
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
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


def check_discrepancy(record, bits):
    """Read the printed ball exactly, including exponents below binary64 range."""
    bounds = re.findall(r"absolute discrepancy bound \[([0-9.eE+-]+) \+/- ([0-9.eE+-]+)\]",
                        record)
    if len(bounds) != 1:
        raise SystemExit("Expected one absolute discrepancy enclosure.")
    center, radius = map(Fraction, bounds[0])
    if radius < 0 or abs(center) + radius >= Fraction(1, 2**bits):
        raise SystemExit(f"The printed enclosure does not certify a discrepancy below 2^(-{bits}).")


def check_moving_records():
    """Verify the moving-axis table, full-degree output and audit coverage."""
    text = (PAPER / "build" / "evidence.tex").read_text()
    boxes = (RECORDS / "moment-boxes.txt").read_text().split("length ")[1:]
    rows, total = [], 0
    for box, length in zip(boxes, (257, 2**31 - 1), strict=True):
        if not box.startswith(f"{length} b "):
            raise SystemExit("Wrong length in the complete mixed-sum record.")
        counts_line = re.search(r"^counts (.+)$", box, re.MULTILINE)
        if not counts_line:
            raise SystemExit(f"No moment counts for length {length}.")
        counts = literal_eval(counts_line[1])
        verified = re.search(r"verified absolute discrepancy < 2\^\(-(\d+)\)", box)
        terms = counts["integrated"]
        if not verified or f"checked unweighted cells {terms} " not in box:
            raise SystemExit(f"Incomplete quadrature cross-check for length {length}.")
        check_discrepancy(box, int(verified[1]))
        total += terms
        columns = (length, counts["subboxes"], terms, counts["moments"])
        rows.append(" & ".join(f"{v:,}" for v in columns)
                    + " & $<2^{-" + verified[1] + r"}$ \\")
    if "\n".join(rows) not in text or f"{total:,} integrated terms" not in text:
        raise SystemExit("The moving-axis table or coverage differs from moment-boxes.txt.")

    cell = (RECORDS / "moment-cell.txt").read_bytes()
    memory = (RECORDS / "moment-memory.txt").read_text()
    peaks = re.findall(r"Maximum resident set size \(kbytes\): (\d+)", memory)
    if (len(peaks) != 2 or memory.count("Exit status: 0") != 2
            or memory.count(sha256(cell).hexdigest() + "  moment-cell.txt") != 2):
        raise SystemExit("Both memory runs must match the same full-degree output.")
    header = re.fullmatch(
        r"length 257 b 14 lambda 36 degree (\d+) working bits (\d+) output bits (\d+)\n"
        r"modulus bits with pi inside (\d+) with pi deferred (\d+)",
        "\n".join(cell.decode().splitlines()[:2]))
    if not header:
        raise SystemExit("Malformed full-degree cell record.")
    numbers = [f"{int(v):,}" for v in (*header.groups(), *peaks)]
    sample = text.split(r"\paragraph{One cell", 1)[1].split(r"\paragraph", 1)[0]
    if re.findall(r"\b\d{1,3}(?:,\d{3})+\b", sample) != numbers:
        raise SystemExit("Full-degree parameters or memory measurements differ from the paper.")

    coupled = (RECORDS / "moment-coupled.txt").read_text().splitlines()
    grid = []
    for line in coupled:
        axes = re.match(r"axes (\d+) (\d+) offset (\d+) ", line)
        if not axes:
            raise SystemExit("Unrecognized coupled-cell record.")
        grid.append(tuple(map(int, axes.groups())))
        check_discrepancy(line, 280)
    if (sorted(grid) != list(product(range(4), range(4), (0, 3)))
            or f"{len(grid)} four-dimensional cells" not in text):
        raise SystemExit("The coupled-cell record does not cover all 32 choices.")
    recovery = (RECORDS / "moment-recovery.txt").read_text().splitlines()
    direct = sum(2 * pow(3, x, 7) % 7 for x in range(257))
    if recovery[0] != (f"length 257 auxiliary prime 7 direct weight sum {direct} "
                       f"recovered residue {direct % 7}"):
        raise SystemExit("Unexpected result of weighted inversion.")
    forced = []
    for q, line in zip((3, 4), recovery[2:], strict=True):
        prefix = f"forced two-point axis {q} "
        if not line.startswith(prefix):
            raise SystemExit(f"Missing two-point audit for F_{q}.")
        forced.append(literal_eval(line.removeprefix(prefix)))
    keys = ("cases", "checked_residues", "nonempty_prefixes")
    totals = [sum(d[k] for d in forced) for k in keys]
    labels = ("nonzero ordered pairs", "auxiliary residues", "nonempty prefixes")
    prose = " ".join(text.split())
    if totals != [13, 576, 35] or any(f"{n} {label}" not in prose
                                     for n, label in zip(totals, labels, strict=True)):
        raise SystemExit("The forced moving-axis counts differ from the reported totals.")
    print(f"Moving-axis table, {total:,} terms, memory records and audit coverage agree.")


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
    check_moving_records()
    iterations = subprocess.check_output([sys.executable, "-B", "long_plan.py"], cwd=BENCH)
    if json.loads(iterations) != json.loads((DATA / "long-plan.json").read_bytes()):
        raise SystemExit("The quadrature call count differs from the archive.")
    print("The quadrature call count matches the archive.")


if __name__ == "__main__":
    main()
