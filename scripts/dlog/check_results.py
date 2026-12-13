"""Reconstruct the timing tables and iteration counts without running benchmarks."""

from pathlib import Path
import json
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BENCH = HERE.parents[1] / "experiments" / HERE.name / "benchmarks"
DATA = BENCH / "results"
REPORTS = ("matched.csv", "profile.csv", "all13.csv", "lean.csv", "lean-matched.csv")


def main():
    with TemporaryDirectory(prefix="dlog-tables-") as tmp:
        data = Path(tmp) / "results"
        shutil.copytree(DATA, data)
        for name in REPORTS:
            (data / name).unlink()
        subprocess.run([sys.executable, "-B", "summarize.py", "--data", str(data)],
                       check=True, cwd=BENCH)
        for name in REPORTS:
            if (data / name).read_bytes() != (DATA / name).read_bytes():
                raise SystemExit(f"Summary differs from the archive: {name}")
            print(f"{name} matches the archive")
    iterations = subprocess.check_output([sys.executable, "-B", "long_plan.py"], cwd=BENCH)
    if json.loads(iterations) != json.loads((DATA / "long-plan.json").read_bytes()):
        raise SystemExit("The quadrature call count differs from the archive.")
    print("The quadrature call count matches the archive.")


if __name__ == "__main__":
    main()
