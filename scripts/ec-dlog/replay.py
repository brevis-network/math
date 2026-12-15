#!/usr/bin/env python3
"""Run the original checks and compare the outputs against saved transcripts."""
import argparse
import difflib
from pathlib import Path
import os
import subprocess
import tempfile
from assemble import restore


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=("base", "lean", "supplement", "all"))
    parser.add_argument("--packages", type=Path,
                        help="Lake package directory containing a built mathlib checkout")
    options = parser.parse_args()
    packages = [str(options.packages.resolve(strict=True))] if options.packages else []
    work = restore()
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    env.pop("PYTHONOPTIMIZE", None)
    runs = {
        "base": (["bash", "checks/run_all.sh"], "verification/samples.log"),
        "lean": (["bash", "formal/check.sh", *packages], "verification/lean.log"),
        "supplement": (["bash", "research/verify.sh", *packages], "research/verify.log"),
    }
    for part, (cmd, saved) in runs.items():
        if options.part not in ("all", part):
            continue
        print(f"Replaying {part} checks", flush=True)
        with tempfile.TemporaryDirectory() as scratch:
            with (Path(scratch) / "stdout").open("wb") as dest:
                result = subprocess.run(cmd, env=env, cwd=work, stdout=dest)
            actual = (Path(scratch) / "stdout").read_bytes()
        if result.returncode:
            print(actual.decode("utf-8", errors="replace")[-5000:])
            result.check_returncode()
        expected = (work / saved).read_bytes()
        if actual != expected:
            diff = difflib.unified_diff(expected.decode().splitlines(True),
                                        actual.decode().splitlines(True), saved, "replayed")
            raise SystemExit("Transcript mismatch\n" + "".join(diff)[:5000])
        print(f"Matched {saved} byte for byte", flush=True)


if __name__ == "__main__":
    main()
