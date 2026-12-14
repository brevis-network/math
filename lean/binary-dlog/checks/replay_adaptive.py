"""Recompute the finite checks of the adaptive method and compare the transcripts.

The default command needs only Python 3.10+ with assertions enabled.
Add --singular for the case requiring NumPy and python-flint.
Replaying the Lean proofs themselves requires bash extra/deterministic.sh.
"""

import argparse
import difflib
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

if __package__:
    from .check_release import CASES, check_log
else:
    from check_release import CASES, check_log

ROOT = Path(__file__).resolve().parents[1]
EXPERIMENTS = ROOT if (ROOT / "tests").is_dir() else ROOT.parents[1] / "experiments" / "binary-dlog"


def run(case):
    path = f"tests/check_{case}.py"
    saved = EXPERIMENTS / f"tests/logs/check-{case}.log"
    flags = ["-B", "-Werror"] if case == "singular" else ["-BS", "-Werror"]
    result = subprocess.run([sys.executable, *flags, path], cwd=EXPERIMENTS, stdout=subprocess.PIPE,
                            text=True, encoding="utf-8", check=True)
    expected = saved.read_text(encoding="utf-8")
    if result.stdout != expected:
        sys.stderr.writelines(difflib.unified_diff(expected.splitlines(True), result.stdout.splitlines(True),
                                                   fromfile=saved.name, tofile=path))
        raise SystemExit(f"Recomputed output differs for {case}")
    print(f"{path} matched {saved.name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", action="store_true",
                        help="include the NumPy and python-flint check")
    args = parser.parse_args()
    check_log((ROOT / "extra/deterministic.log").read_text(encoding="utf-8"),
              lambda name: sha256((ROOT / name).read_bytes()).hexdigest())
    print("Seven Lean source digests and recorded replay list matched.", flush=True)
    cases = CASES+(("singular",) if args.singular else ())
    for case in cases:
        run(case)
    print(f"All {len(cases)} finite checks matched their saved outputs.")


if __name__ == "__main__":
    main()
