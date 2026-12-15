"""Rebuild a Lean result from fresh object files and check all its local declarations."""

from __future__ import annotations

import argparse
import concurrent.futures
from contextlib import nullcontext
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "formal"
REVISION = "5450b53e5ddc75d46418fabb605edbf36bd0beb6"
VERSION = "4.30.0-rc2"
DISTRIBUTION = (("ECSolve", HERE), ("DLog", HERE), ("ECIdentity", BASE))
IMPORTS = re.compile(r"(?m)^(?:(?:public|private|meta) +)*import +([\w.]+)")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def available():
    sources = {}
    for name, folder in DISTRIBUTION:
        for path in sorted((folder / name).rglob("*.lean")):
            module = ".".join(path.relative_to(folder).with_suffix("").parts)
            sources[module] = path
        main = folder / (name + ".lean")
        if main.is_file():
            sources[name] = main
    for src in sorted((HERE / "auxiliary").glob("*.lean")):
        if src.stem in sources:
            raise ValueError(f"Conflicting module {src.stem}")
        sources[src.stem] = src
    return sources


def digest(body):
    return hashlib.sha256(body).hexdigest()


def plan(all_modules=False):
    """Take a single copy of each input, including the root import."""
    sources = available()
    data, deps = {}, {}

    def visit(m):
        if m in data:
            return
        if m not in sources:
            raise RuntimeError(f"Missing local import {m}")
        data[m] = sources[m].read_bytes()
        imports = IMPORTS.findall(data[m].decode("utf-8"))
        deps[m] = [n for n in imports if n.split(".")[0] not in {"Lean", "Init", "Std", "Mathlib"}]
        for n in deps[m]:
            visit(n)

    for m in ["ECSolve", *IMPORTS.findall((HERE / "Examples.lean").read_text())]:
        if m in sources:
            visit(m)
    if all_modules:
        remaining = sorted(set(sources) - set(data))
        extras = [m for m in remaining if m.startswith(("ECSolve.", "DLog."))]
        for m in extras:
            visit(m)
        if extras:
            extra = "".join("import " + m + "\n" for m in extras).encode()
            data["ECSolve"] = extra + data["ECSolve"]
            deps["ECSolve"] = extras + deps["ECSolve"]
    for m in data:
        if m != "ECSolve" and "ECSolve" in deps[m]:
            raise ValueError(f"{m} imports the umbrella module")
    return sources, data, deps


def run(packages: Path, jobs: int, all_modules=False, logdir=None, replay=False, fresh=False,
        build_dir=None, slow=False):
    if jobs < 1:
        raise ValueError("jobs must be positive")
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True)
    if "version " + VERSION + "," not in version:
        raise SystemExit("Please use the version in lean-toolchain")
    root = packages / "mathlib"
    if (root / ".git").exists():
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=root).strip()
        if actual != REVISION:
            raise SystemExit("Different mathlib revision " + actual)
        print("mathlib", actual)
    else:
        print("Using prebuilt mathlib. Its revision could not be checked from Git.")
    libs = sorted(packages.glob("*/.lake/build/lib/lean"))
    if not libs:
        raise SystemExit("No package object directories found under " + str(packages))
    sources, data, deps = plan(all_modules)
    baseline = {m: digest(sources[m].read_bytes()) for m in data}
    for name in data:
        if not (name == "ECSolve" and all_modules) and digest(data[name]) != baseline[name]:
            raise RuntimeError("Modified while taking snapshot " + name)
    print(version.strip())
    print(f"Building {len(data)} modules with {jobs} process(es)", flush=True)
    metadata = {name: (HERE / name).read_bytes()
                for name in ("lean-toolchain", "Audit.lean", "Examples.lean")}
    if slow:
        metadata["SlowExamples.lean"] = (HERE / "SlowExamples.lean").read_bytes()
    if logdir:
        logdir = Path(logdir).resolve()
        logdir.mkdir(parents=True, exist_ok=False)
    start = monotonic()
    if build_dir:
        build_dir = Path(build_dir).resolve()
        build_dir.mkdir(parents=True, exist_ok=False)
        print("Keeping build products in", build_dir, flush=True)
    with (nullcontext(build_dir) if build_dir else
          tempfile.TemporaryDirectory(prefix="ec-reconstruction-")) as d:
        tmp = Path(d)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *libs]))
        env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_NUM_THREADS", "1")
        for file, body in metadata.items():
            (tmp / file).write_bytes(body)
        for name, body in data.items():
            path = (tmp / Path(*name.split("."))).with_suffix(".lean")
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(body)
        graph = TopologicalSorter(deps)
        graph.prepare()

        def build(name):
            rel = Path(*name.split("."))
            cmd = ["lean", "-DwarningAsError=true"]
            if name in data:
                cmd.extend(["-o", str(rel.with_suffix(".olean"))])
            cmd.append(str(rel.with_suffix(".lean")))
            proc = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if logdir:
                (logdir / (name + ".log")).write_text(proc.stdout)
            if proc.returncode:
                print(proc.stdout, file=sys.stderr, flush=True)
                raise RuntimeError("Failed to compile " + name)
            for names in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout):
                extra = set(x.strip() for x in names.split(",")) - ALLOWED
                if extra:
                    raise RuntimeError(f"{name} reported additional axioms {extra}")
            return proc.stdout

        waiting, pending, done = [], {}, set()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
            while graph.is_active():
                waiting.extend(sorted(graph.get_ready(), reverse=True))
                while waiting and len(pending) < jobs:
                    module = waiting.pop()
                    pending[executor.submit(build, module)] = module
                result = next(concurrent.futures.as_completed(pending))
                name = pending.pop(result)
                out = result.result()
                graph.done(name)
                done.add(name)
                print(f"{len(done):4}/{len(data)} {name} {digest(data[name])}", flush=True)
                if name == "ECSolve":
                    print(out, end="")
        if done != data.keys():
            raise RuntimeError("Incomplete dependency graph")
        audit = build("Audit")
        print(audit, end="")
        checked = set(re.findall(r"(?m)^Module audit ([\w.]+) ", audit))
        if checked != set(data):
            raise RuntimeError("Module coverage mismatch " + str(sorted(checked ^ set(data))))
        print("Finite examples", flush=True)
        examples = build("Examples")
        print(examples, end="", flush=True)
        if examples.strip().splitlines() != [
            "[0, 53]", "[17]", "[0, 0, 0, 9, 0, 0]", "[27, 0, 0, 0, 23, 0]", "35", "true"
        ]:
            raise RuntimeError("Unexpected example results")
        if slow:
            print("Running the unshortened algorithm on three tiny inputs", flush=True)
            values = build("SlowExamples")
            print(values, end="", flush=True)
            if values.strip().splitlines() != ["(1, some 0)", "some (1, none)", "some (2, some 1)"]:
                raise RuntimeError("Unexpected SlowExamples output")
        if fresh or replay:
            prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True)
            checker = str(Path(prefix.strip()) / "bin/leanchecker")
            def recheck(label, arguments, expected):
                print("Starting leanchecker", label, flush=True)
                proc = subprocess.run([checker, "--verbose", *arguments], cwd=tmp, env=env,
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if logdir:
                    (logdir / (label + ".log")).write_text(proc.stdout)
                if proc.returncode or set(proc.stdout.splitlines()) != expected:
                    print(proc.stdout, file=sys.stderr, flush=True)
                    raise RuntimeError(f"leanchecker {label} failed ({proc.returncode})")
                print("leanchecker", label, "passed", flush=True)
            if replay:
                roots = sorted({m.split(".")[0] for m in data})
                recheck("per-module", roots, {"replaying " + m for m in data})
            if fresh:
                recheck("fresh", ["--fresh", "ECSolve"], {"replaying ECSolve with --fresh"})
        for name, expected in baseline.items():
            if digest(sources[name].read_bytes()) != expected:
                raise RuntimeError("Modified during checking " + name)
        for name, body in metadata.items():
            if (HERE / name).read_bytes() != body:
                raise RuntimeError("Modified during checking " + name)
        print(f"PASS  {len(done)} source modules audited in {monotonic()-start:.1f} s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("packages", type=Path, help="parent of mathlib and sibling packages")
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("--all", action="store_true", help="also load independent local studies")
    parser.add_argument("--logdir", type=Path, help="new directory for individual compiler logs")
    parser.add_argument("--replay", action="store_true", help="replay each module against its imports")
    parser.add_argument("--fresh", action="store_true", help="replay the root and imports in an empty Lean environment")
    parser.add_argument("--build-dir", type=Path, help="create and retain a new directory of compiled modules")
    parser.add_argument("--slow", action="store_true", help="also execute three tests without the initial short-order scan")
    args = parser.parse_args()
    run(args.packages.resolve(), args.jobs, args.all, args.logdir, args.replay, args.fresh,
        args.build_dir, args.slow)
