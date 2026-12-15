"""Compile and replay the supplementary statements after building DLog.

The full block and lift files are now in DLog.Polyspace. The entry
points in verification provide independent axiom reports.

Run `lake env python3 verification/check_lifted.py` from lean/dlog/.
"""

from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
import os
import subprocess


def main():
    src = Path(__file__).resolve().parent
    with TemporaryDirectory() as out:
        tmp = Path(out)
        env = os.environ.copy()
        # Preserve relative entries supplied by Lake when changing directory.
        paths = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        env["LEAN_PATH"] = os.pathsep.join([out, *paths])
        env["LEAN_NUM_THREADS"] = "1"
        for name in ("PrimeField", "Extension", "RootCRT", "SingleRoot", "Blocks",
                     "MomentRows", "MomentWorkspace", "MomentLayers", "Coupled", "Moments"):
            file = name + ".lean"
            copyfile(src/file, tmp/file)
            print("Compiling", file, flush=True)
            subprocess.run(["lean", "-DwarningAsError=true", "-o", name+".olean", file],
                           cwd=tmp, env=env, check=True)
            subprocess.run(["leanchecker", "--verbose", name],
                           cwd=tmp, env=env, check=True)


if __name__ == "__main__":
    main()
