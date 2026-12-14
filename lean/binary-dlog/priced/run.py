"""Kernel-check a fixed numerical single-tape bound in a fresh source mirror.

The frozen Lean project must already be built. Only the isolated work
directory is written. Every invocation uses a fresh directory.
"""

import argparse
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
from make import generate, here, project

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes")
parser.add_argument(
    "--work", type=Path, help="fresh scratch directory, default a temporary directory"
)
parser.add_argument("--generate-only", action="store_true")
parser.add_argument(
    "--replay", action="store_true", help="also replay the generated modules with leanchecker"
)
parser.add_argument(
    "--fresh",
    action="store_true",
    help="also replay the final theorem and all imports from an empty environment",
)
parser.add_argument(
    "--external", action="store_true", help="also compute the older external estimate for comparison"
)
opt = parser.parse_args()
if opt.jobs < 1:
    parser.error("a positive number of jobs is required")
if opt.work:
    work = opt.work.resolve()
    if work.is_relative_to(project):
        parser.error("place the scratch directory outside the project")
    work.mkdir(parents=True, exist_ok=False)
else:
    work = Path(tempfile.mkdtemp(prefix="binary-priced-")).resolve()
print("Scratch directory", work, flush=True)
deps = generate(work)
print("Generated", len(deps), "modules", flush=True)
if opt.generate_only:
    sys.exit(0)
formal = project / "formal"
lib = (formal / ".lake/build/lib/lean").resolve()
if not (lib / "BinaryPT/Semantics.olean").is_file():
    sys.exit("Build the pinned formal project first.")
leanprefix = Path(
    subprocess.check_output(["lean", "--print-prefix"], cwd=formal, text=True).strip()
)
lean = str(leanprefix / "bin/lean")
paths = (
    [work, lib]
    + [x.resolve() for x in sorted((formal / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    + [leanprefix / "lib/lean"]
)
env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": os.pathsep.join(map(str, paths))}


def run(cmd, log):
    with log.open("w") as out:
        p = subprocess.run(cmd, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT, check=False)
    if p.returncode:
        print(log.read_text()[:3000], file=sys.stderr)
        raise RuntimeError(f"command failed, status {p.returncode}, see {log}")


def compile_module(module):
    start = time.monotonic()
    stem = "QuantPT/" + module
    run(
        [lean, "-s", "65536", "-DwarningAsError=true", "-o", stem + ".olean", stem + ".lean"],
        work / (stem + ".log"),
    )
    print(f"{module} {time.monotonic()-start:.1f} s", flush=True)


done = set()
pending = set(deps)
running = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
    while pending or running:
        for m in sorted(pending):
            if len(running) >= opt.jobs:
                break
            if deps[m] <= done:
                pending.remove(m)
                running[pool.submit(compile_module, m)] = m
        if not running:
            raise RuntimeError("dependency cycle")
        finished, _ = concurrent.futures.wait(
            running, return_when=concurrent.futures.FIRST_COMPLETED
        )
        for f in finished:
            f.result()
            done.add(running.pop(f))
print("Built", len(done), "modules with warnings as errors", flush=True)
for name in ["Audit"] + (["export"] if opt.external else []):
    source = Path(name + ".lean")
    shutil.copyfile(here / source, work / source)
    out = work / (name + ".log")
    run([lean, "-s", "65536", "-DwarningAsError=true", str(source)], out)
    print(out.read_text().strip(), flush=True)
for mode, args in ([("grades", []), ("landmarks", ["--landmarks"])] if opt.external else []):
    out = work / (mode + ".log")
    run([sys.executable, "-B", str(here / "check.py"), "ast.txt", *args], out)
    print(out.read_text().strip(), flush=True)
if opt.replay:
    checker = str(leanprefix / "bin/leanchecker")
    replay = work / "replay.log"
    names = ["QuantPT." + m for m in sorted(done)]
    run([checker, "--verbose", "QuantPT"], replay)
    if set(replay.read_text().splitlines()) != {"replaying " + n for n in names}:
        raise RuntimeError("replay coverage mismatch")
    print("Replayed", len(names), "modules, see", replay, flush=True)

if opt.fresh:
    checker = str(leanprefix / "bin/leanchecker")
    fresh = work / "fresh.log"
    run([checker, "--fresh", "--verbose", "QuantPT.PriceNumber"], fresh)
    if not fresh.read_text().startswith("replaying QuantPT.PriceNumber with --fresh"):
        raise RuntimeError("fresh replay coverage mismatch")
    print("Replayed QuantPT.PriceNumber from an empty environment, see", fresh, flush=True)
