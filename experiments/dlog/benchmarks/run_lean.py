"""From lean/dlog/ run lake env python3 ../../experiments/dlog/benchmarks/run_lean.py MODE.

The recorded Lean comparison covers the version 1 signed-ball solver.
Requires the DLog library. Outputs are written to stdout, diagnostics to
stderr. The interpreter timers exclude module imports and elaboration.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from shutil import copyfile


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("check","prefix","rank1","controls"))
    cli.add_argument("--cpu", type=int)
    args = cli.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    source = Path(__file__).resolve().parent
    lean = source.parents[2] / "lean" / source.parent.name
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        for file in (source/"Branch.lean", source/"LeanTimer.lean", source/"LeanControls.lean",
                     lean / "verification" / "PairedPrimeField.lean"):
            copyfile(file, tmp/file.name)
        env = os.environ.copy()
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([folder,*paths])
        env["LEAN_NUM_THREADS"] = "1"

        def run(*parts, stdout=None):
            subprocess.run(list(parts), cwd=tmp, env=env, stdout=stdout, check=True)

        def compile_module(name):
            run("lean","-j1","-DwarningAsError=true","-o",name+".olean",name+".lean",
                stdout=None if args.mode == "check" else sys.stderr)

        compile_module("PairedPrimeField")
        if args.mode == "check":
            compile_module("Branch")
            for name in ("PairedPrimeField","Branch"):
                run("leanchecker","--verbose",name)
        elif args.mode == "controls":
            run("lean","-j1","-DwarningAsError=true","--run","LeanControls.lean")
        else:
            run("lean","-j1","-DwarningAsError=true","--run","LeanTimer.lean",args.mode)


if __name__ == "__main__":
    main()
