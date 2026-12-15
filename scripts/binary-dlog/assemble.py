#!/usr/bin/env python3
"""Rebuild the standalone binary-logarithms release from the tagged repository.

Only members of the pinned source manifest participate. The split repository
uses different Markdown link paths, which we translate back before hashing.
The proof, program and TeX sources themselves are copied byte for byte.
"""
import argparse
import hashlib
import posixpath
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPER = "preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026"
LEAN = "lean/binary-dlog"
EXPERIMENTS = "experiments/binary-dlog"
SCRIPTS = "scripts/binary-dlog"
DIST = ROOT / "dist/binary-dlog"
SPECIAL = {
    "README.md": PAPER+"/README.zh.md",
    "README.en.md": PAPER+"/README.md",
    "paper/binary-logarithms.tex": PAPER+"/build/main.tex",
    "paper/README.md": PAPER+"/chapters.zh.md",
    "paper/build.py": SCRIPTS+"/build_paper.py",
    "paper/build.sha256": SCRIPTS+"/standalone-paper.sha256",
    "paper/hexagon-source.sha256": PAPER+"/hexagon-source.sha256",
    "output/pdf/binary-logarithms.pdf": PAPER+"/paper.pdf",
    "build_release.py": SCRIPTS+"/build_release.py",
    "LICENSES/MIT.txt": LEAN+"/LICENSE",
    "LICENSES/CC-BY-4.0.txt": "LICENSES/CC-BY-4.0.txt",
}


def location(name):
    if name in SPECIAL:
        return SPECIAL[name]
    top, _, tail = name.partition("/")
    if top in ("formal", "bare", "priced", "checks", "extra", "oracle", "output"):
        return LEAN+"/"+name
    if top in ("reference", "tests", "notes"):
        return EXPERIMENTS+"/"+name
    if name.startswith("paper/bundles"):
        return PAPER+"/supplement/"+tail
    if top == "paper" and tail.endswith(".tex"):
        return PAPER+"/build/"+tail
    if top in ("GUIDE.zh.md", "short-proof.md", "CITATION.cff", "research"):
        return PAPER+"/"+name
    raise ValueError(f"Unmapped release member {name}")


def read_hashes(path):
    items = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if (not re.fullmatch(r"[a-f0-9]{64}", digest) or name in items or
                not re.fullmatch(r"[a-zA-Z0-9._/-]+", name) or
                Path(name).is_absolute() or ".." in Path(name).parts):
            raise ValueError(f"Invalid manifest entry {name!r}")
        items[name] = digest
    return items


def layout(members):
    names = list(members)+["reference", "paper/bundles", "output/proof", "output/bitproof", "output/singleproof"]
    paths = {n: location(n) for n in names}
    if len(set(paths.values())) != len(names):
        raise ValueError("Multiple files would share a repository path")
    return paths


def translate(data, old_name, new_name, mapping):
    if not old_name.endswith(".md"):
        return data

    def rewrite(match):
        url = match.group(1)
        if url.startswith(("https://", "http://", "#")):
            return match.group()
        path, sep, anchor = url.partition("#")
        old_target = posixpath.normpath(posixpath.join(posixpath.dirname(old_name), path))
        target = mapping[old_target]
        rel = posixpath.relpath(target, posixpath.dirname(new_name) or ".")
        return "]("+rel+("/" if path.endswith("/") else "")+sep+anchor+")"

    return re.sub(r"\]\(([^)]+)\)", rewrite, data.decode("utf-8")).encode("utf-8")


def restore(dest, proof_dir=None):
    members = read_hashes(HERE / "standalone.sha256")
    mapping = layout(members)
    inverse = {to: src for src, to in mapping.items()}
    for name, digest in members.items():
        path = ROOT / mapping[name]
        if path.is_symlink() or not path.resolve().is_relative_to(ROOT):
            raise ValueError(f"Unexpected source path {path}")
        data = translate(path.read_bytes(), mapping[name], name, inverse)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Does not match the pinned source digest: {mapping[name]}")
        out = dest / name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
    if proof_dir:
        for folder in ("proof", "bitproof", "singleproof"):
            for leaf in ("solve.ndjson.zst", "statement.ndjson.zst"):
                shutil.copyfile(proof_dir / folder / leaf, dest / "output" / folder / leaf)
    print(f"Verified {len(members)} standalone files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-dir", type=Path, help="also pack exports from proof/, bitproof/ and singleproof/")
    parser.add_argument("--check", action="store_true", help="verify without copying ZIPs into dist/")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="binary-dlog-source-") as tmp:
        base = Path(tmp)
        restore(base, args.proof_dir)
        cmd = [sys.executable, "-BS", "build_release.py"]
        if args.proof_dir:
            cmd.append("--with-proof")
        subprocess.run(cmd, cwd=base, check=True)
        expected = read_hashes(ROOT / PAPER / "SHA256SUMS.txt")
        archives = sorted((base / "output/source").glob("*.zip"))
        if len(archives) != (4 if args.proof_dir else 1):
            raise ValueError("Missing archive")
        for path in archives:
            if hashlib.sha256(path.read_bytes()).hexdigest() != expected[path.name]:
                raise ValueError(f"Rebuilt archive differs: {path.name}")
            print(f"{path.name} matched the release digest.")
            if not args.check:
                DIST.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(path, DIST / path.name)


if __name__ == "__main__":
    main()
