#!/usr/bin/env python3
"""Offline consistency check for the published Lean sources and verification logs.

This reads the supplied hashes and reports. A new kernel replay requires
verify-all.sh. An unsigned archive cannot authenticate itself.
"""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "verification"
LIBRARIES = ("Log", "Kummer", "Hecke", "Hermite", "Two", "Circle", "Secant", "CM", "PT")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def expect(ok, message):
    if not ok:
        raise ValueError(message)


def text(path):
    return path.read_text(encoding="utf-8")


@lru_cache(maxsize=None)
def local_directory(directory):
    resolved = directory.resolve()
    return resolved == ROOT or ROOT in resolved.parents


def check_manifest(path):
    names = set()
    for line in text(path).splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        expect(match, f"Malformed SHA-256 entry in {path.name}")
        digest, name = match.groups()
        source = ROOT / name
        expect(local_directory(source.parent) and not source.is_symlink(),
               f"Unrecognized source path {name}")
        expect(name not in names, f"Duplicate SHA-256 entry for {name}")
        expect(sha256(source.read_bytes()).hexdigest() == digest, f"Hash mismatch for {name}")
        names.add(name)
    expect(names, f"Empty manifest {path}")
    return names


def check_totals(log, counts, name):
    summaries = re.findall(r"^Checked (\d+) modules, (\d+) declarations and (\d+) theorems$",
                           log, re.MULTILINE)
    expect(summaries == [tuple(map(str, counts))], f"Inconsistent totals for {name}")
    deps = re.findall(r"^Transitive axiom dependencies \[([^\]]*)\]$", log, re.MULTILINE)
    expect(len(deps) == 1 and set(deps[0].split(", ")) <= ALLOWED,
           f"Unexpected axiom list for {name}")


def check_library(suffix, files, version):
    folder = LOGS if suffix == "Log" else LOGS / suffix.lower()
    name = "Binary" + suffix
    manifest = check_manifest(folder / "sources.sha256")
    files.update(manifest)
    paths = [ROOT / f"{name}.lean", *(ROOT / name).rglob("*.lean")]
    expected = []
    for path in paths:
        relative = path.relative_to(ROOT)
        expect(relative.as_posix() in manifest, f"Missing source hash for {relative}")
        expected.append(".".join(relative.with_suffix("").parts))
    log = text(folder / "check.txt")
    expect(log.startswith(f"Lean (version {version},") and
           "Build completed successfully" in log and
           "The axiom audit and kernel replay cover all " in log, f"Incomplete log for {name}")
    audited = re.findall(r"^(Binary\S+)\s+(\d+) declarations\s+(\d+) theorems$", log, re.MULTILINE)
    replayed = re.findall(r"^replaying (\S+)$", log, re.MULTILINE)
    expect(Counter(m for m, _, _ in audited) == Counter(expected),
           f"Source and axiom lists differ for {name}")
    expect(Counter(replayed) == Counter(expected), f"Source and replay lists differ for {name}")
    counts = len(expected), sum(int(d) for _, d, _ in audited), sum(int(t) for _, _, t in audited)
    check_totals(log, counts, name)
    return name, counts


def main():
    files = check_manifest(LOGS / "additional.sha256")
    version = text(ROOT / "lean-toolchain").strip().split(":v")[-1]
    build = text(LOGS / "build.txt")
    expect("Build completed successfully" in build, "No successful default build in build.txt")
    counts = dict(check_library(suffix, files, version) for suffix in LIBRARIES)
    missing = {p.name for p in ROOT.glob("*.lean")} - files
    expect(not missing, f"Unlisted root Lean files: {sorted(missing)}")
    merged = text(LOGS / "all.txt")
    rows = re.findall(r"^(Binary\S+)\s+(\d+) modules\s+(\d+) declarations\s+(\d+) theorems$",
                      merged, re.MULTILINE)
    table = {name: (int(m), int(d), int(t)) for name, m, d, t in rows}
    expect(len(rows) == len(table) and table == counts, "Component and joint reports differ")
    totals = tuple(map(sum, zip(*counts.values())))
    check_totals(merged, totals, "joint audit")
    distinct = re.search(r"^Distinct declaration names (\d+)$", merged, re.MULTILINE)
    partial = re.search(r"^Project entries marked partial (\d+), all ending in \._unsafe_rec$",
                        merged, re.MULTILINE)
    expect(distinct and 0 < int(distinct.group(1)) <= totals[1], "Invalid distinct-name count")
    expect(partial and int(partial.group(1)) <= totals[1], "Missing partial-entry audit")
    expect("Project entries marked unsafe 0" in merged.splitlines(), "Unexpected unsafe entries")
    pt = text(LOGS / "pt" / "check.txt")
    statements = ("BinaryDLP.polynomial_time", "BinaryDLP.arithmetic_correct",
                  "BinaryDLP.transport", "BinaryPT.discrete_logarithm", "BinaryPT.one_tape",
                  "BinaryPT.total", "BinaryPT.alphabet")
    for theorem in statements:
        for report in (merged, pt):
            line = re.search(rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$",
                             report, re.MULTILINE)
            expect(line and set(line.group(1).split(", ")) <= ALLOWED,
                   f"Missing or unexpected dependencies for {theorem}")
    expect("Theorem BinaryDLP.polynomial_time has exact type BinaryDLP.PolynomialTime"
           in pt.splitlines(), "Missing exact-type check")
    for root in ("BinaryDLP.PolynomialTime", "BinaryDLP.polynomial_time"):
        row = re.search(rf"^Closure {re.escape(root)} +(\d+) names +(\d+) local"
                        r" +0 unsafe +0 partial$", pt, re.MULTILINE)
        expect(row and 0 < int(row.group(2)) <= int(row.group(1)),
               f"Missing or unsafe dependency closure for {root}")
    fresh = text(LOGS / "pt" / "fresh.txt").splitlines()
    expect("replaying BinaryPT.Solve with --fresh" in fresh and "exit_status 0" in fresh,
           "Missing successful fresh replay record for BinaryPT.Solve")
    print(f"Checked SHA-256 for {len(files)} distinct files and the stored Lean {version} logs.")
    print(f"{'Library':15s} {'Modules':>8s} {'Declarations':>13s} {'Theorems':>10s}")
    for name, (m, d, t) in [*counts.items(), ("Total", totals)]:
        print(f"{name:15s} {m:8d} {d:13d} {t:10d}")
    print(f"Distinct names {distinct.group(1)}, partial entries {partial.group(1)}, unsafe entries 0.")
    print("Both public dependency closures record zero partial and zero unsafe entries.")
    print("The recorded source, audit and replay lists agree. This did not rerun Lean.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as err:
        sys.exit(str(err))
