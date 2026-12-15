"""Repeat the long-running modular moment checks and compare their transcripts."""

import argparse
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
EXPERIMENTS = HERE.parents[1] / "experiments" / HERE.name
CHECKS = {
    "boxes": (("audit_moments.py", "--compare-cells"),
              ("audit_moments.py", "--large", "--compare-cells")),
    "recovery": (("audit_moment_solver.py",), ("audit_moment_solver.py", "--fields", "3", "4")),
    "cell": (("audit_full_cell.py",),),
    "coupled": (("audit_coupled.py",),),
}


def check(name, jobs):
    output = []
    for script, *args in CHECKS[name]:
        if name in ("recovery", "boxes"):
            args += ["--jobs", str(jobs)]
        print("Running", script, *args, flush=True)
        output.append(subprocess.check_output([sys.executable, "-B", script, *args],
                                              cwd=EXPERIMENTS, text=True))
    record = EXPERIMENTS / "verification" / f"moment-{name}.txt"
    expected, actual = record.read_text(), "".join(output)
    if actual != expected:
        raise SystemExit("".join(unified_diff(expected.splitlines(True), actual.splitlines(True),
                                              fromfile=record.name, tofile="new output")))
    print(record.name, "matches the new run.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--only", choices=tuple(CHECKS))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    for name in ([args.only] if args.only else CHECKS):
        check(name, args.jobs)


if __name__ == "__main__":
    main()
