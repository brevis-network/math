"""From lean/ run lake env python3 ../experiments/benchmarks/run_lean.py MODE.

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
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        for file in (source/"Branch.lean", source/"LeanTimer.lean", source/"LeanControls.lean",
                     source.parents[1]/"lean"/"verification"/"PrimeField.lean"):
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

        compile_module("PrimeField")
        if args.mode == "check":
            compile_module("Branch")
            for name in ("PrimeField","Branch"):
                run("leanchecker","--verbose",name)
        elif args.mode == "controls":
            run("lean","-j1","-DwarningAsError=true","--run","LeanControls.lean")
        else:
            run("lean","-j1","-DwarningAsError=true","--run","LeanTimer.lean",args.mode)


if __name__ == "__main__":
    main()
