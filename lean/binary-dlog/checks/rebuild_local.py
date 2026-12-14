"""Build the public theorem with fresh project objects and local dependency sources.

Run from an existing checkout after Lake has obtained the pinned dependencies.
Only the dependency Git objects are reused. The output stays in a new folder.
Python 3.10+, git and the project's Lean toolchain are required.
"""

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(*command, folder):
    subprocess.run(command, cwd=folder, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, default=ROOT / "formal/.lake/packages",
                        help="source directory containing the dependency Git repositories")
    parser.add_argument("--work", type=Path, help="new directory outside this project")
    parser.add_argument("--all", action="store_true", help="also build all project libraries")
    options = parser.parse_args()
    src = options.deps.resolve()
    if options.work:
        dest = options.work.resolve()
        if dest.is_relative_to(ROOT) or dest.is_relative_to(src):
            parser.error("--work must be outside both the checkout and its dependencies")
        dest.mkdir(parents=True, exist_ok=False)
    else:
        dest = Path(tempfile.mkdtemp(prefix="binary-recheck-"))
    print("Working directory", dest, flush=True)
    formal = dest / "formal"
    for name in ("formal", "checks", "bare", "oracle", "extra", "priced"):
        shutil.copytree(ROOT / name, dest / name,
                        ignore=shutil.ignore_patterns(".lake", "__pycache__", "*.olean", "*.ilean"))
    packages = json.loads((formal / "lake-manifest.json").read_text())["packages"]
    for package in packages:
        name = package["name"]
        rev = package["rev"]
        if package["type"] != "git" or not name.isidentifier():
            raise ValueError(f"Expected a pinned Git dependency, got {name}")
        repo = src / name
        if not (repo / ".git").exists():
            raise FileNotFoundError(repo)
        target = formal / ".lake/packages" / name
        target.mkdir(parents=True)
        run("git", "init", "--quiet", folder=target)
        run("git", "remote", "add", "origin", package["url"], folder=target)
        run("git", "fetch", "--quiet", "--depth=1", "--no-tags", str(repo), rev, folder=target)
        run("git", "checkout", "--quiet", "--detach", rev, folder=target)
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=target, text=True).strip()
        if actual != rev:
            raise ValueError(f"Revision mismatch for {name}")
        print(rev, name, flush=True)
    if next(formal.rglob("*.olean"), None) is not None:
        raise ValueError("Unexpected object file in the source checkout")
    run("python3", "-BS", "verify-logs.py", folder=formal)
    run("lake", "env", "lean", "--version", folder=formal)
    run("lake", "--no-cache", "build", "BinaryPT.Solve", folder=formal)
    if options.all:
        run("lake", "--no-cache", "build", folder=formal)
    run("lake", "env", "bash", "../checks/check.sh", folder=formal)
    run("lake", "env", "bash", "../checks/abstract.sh", folder=formal)
    run("lake", "env", "bash", "../bare/check.sh", folder=formal)
    print("Public statement, abstract field and bit-level checks passed.", flush=True)


if __name__ == "__main__":
    main()
