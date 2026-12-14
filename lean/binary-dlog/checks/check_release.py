"""Check release ZIPs and their SHA-256 manifests with Python's standard library.

Run with no arguments to check the files listed in output/source/SHA256SUMS,
or name an individual ZIP. When verifying a download, compare the outer
digest with a trusted copy. A matching internal manifest alone cannot
authenticate an archive or check a mathematical proof.
"""

import argparse
import re
import stat
from hashlib import sha256
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

CASES = ("budget", "diagonal", "dual", "blocks", "panels", "condense",
         "projector", "mixed", "merges", "adaptive", "stationary")
MODULES = ("DiagonalShift", "Stationary", "Adaptive", "Resolvent", "RankLoss",
           "Condenser", "Budget")


def check_log(log, digest):
    names = re.findall(r"^([a-f0-9]{64})  (\w+)\.lean$", log, re.MULTILINE)
    replay = re.findall(r"^replaying (\w+)$", log, re.MULTILINE)
    if sorted(n for _, n in names) != sorted(MODULES) or sorted(replay) != sorted(MODULES):
        raise ValueError("Wrong module list in extra/deterministic.log")
    for expected, module in names:
        path = "extra/"+module+".lean"
        if digest(path) != expected:
            raise ValueError(f"Stale Lean transcript for {path}")
    if "sorryAx" in log or "error:" in log or not log.endswith("All seven modules replayed successfully.\n"):
        raise ValueError("Check the Lean transcript for an incomplete proof")


ROOT = Path(__file__).resolve().parents[1]
STEM = "binary-logarithms"
PREFIX = STEM + "/"
FOLDERS = {"source": None, "complete": "proof", "bits": "bitproof", "single": "singleproof"}
EXPECTED = {f"{STEM}-{name}.zip": folder for name, folder in FOLDERS.items()}
DIGESTS = {
    "proof": "checks/exports.sha256",
    "bitproof": "bare/exports.sha256",
    "singleproof": "priced/clean-exports.sha256",
}
MAIN = {"paper/build.py", "paper/binary-logarithms.tex", "output/pdf/binary-logarithms.pdf"}
REQUIRED = MAIN | {
    "formal/BinaryPT/Solve.lean", "bare/BitDLPSolve.lean", "priced/SingleSolve.lean",
    "priced/kernel/PriceNumber.lean", "paper/adaptive.tex", "paper/stationary.tex",
    "reference/stationary.py", "tests/check_blocks.py", "tests/check_budget.py",
    "extra/Resolvent.lean", "extra/RankLoss.lean", "extra/Adaptive.lean",
    "extra/Budget.lean", "tests/check_panels.py", "reference/adaptive.py",
    "checks/check_release.py", "research/adaptive.md", "extra/Stationary.lean",
    "checks/replay_adaptive.py", "extra/deterministic.log", "extra/deterministic.sh",
    "paper/condense.tex", "extra/Condenser.lean", "tests/check_mixed.py",
    "paper/projector.tex", "tests/check_projector.py", "tests/logs/check-projector.log",
    "tests/check_condense.py", "tests/logs/check-mixed.log", "tests/logs/check-condense.log",
}
for case in (*CASES, "singular"):
    REQUIRED.update((f"tests/check_{case}.py", f"tests/logs/check-{case}.log"))
REQUIRED.update(f"extra/{module}.lean" for module in MODULES)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_manifest(data):
    result = {}
    for line in data.decode("utf-8").splitlines():
        item = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        require(item is not None, f"Invalid digest line {line!r}")
        digest, name = item.groups()
        require(name not in result, f"Duplicate digest for {name}")
        result[name] = digest
    require(result, "Empty digest list")
    return result


def digest(stream, dest=None):
    h = sha256()
    for chunk in iter(lambda: stream.read(1024*1024), b""):
        h.update(chunk)
        if dest is not None:
            dest.write(chunk)
    return h.hexdigest()


def file_digest(path):
    with path.open("rb") as f:
        return digest(f)


def filename(entry):
    raw = entry.orig_filename
    require(raw == entry.filename and raw.startswith(PREFIX), f"Bad archive path {raw!r}")
    name = raw[len(PREFIX):]
    rel = PurePosixPath(name)
    require(rel.parts and rel.as_posix() == name and not rel.is_absolute(), f"Bad path {name!r}")
    require(".." not in rel.parts and "\\" not in name and ":" not in name, f"Bad path {name!r}")
    require(all(c.isprintable() for c in name), f"Invalid file name {name!r}")
    require(stat.S_ISREG(entry.external_attr >> 16), f"Not a regular file {name!r}")
    return name


def check(path, compare_tree, dest):
    require(path.name in EXPECTED, f"Unrecognized release name {path.name}")
    folder = EXPECTED[path.name]
    outer = path.parent / "SHA256SUMS"
    if outer.is_file():
        require(read_manifest(outer.read_bytes()).get(path.name) == file_digest(path),
                f"Wrong outer SHA-256 for {path}")
    else:
        print(f"{path.name} has no adjacent outer manifest. Checking contents only.")
    with ZipFile(path) as archive:
        names = [filename(item) for item in archive.infolist()]
        require(len(names) == len({n.casefold() for n in names}), "Duplicate archive paths")
        require("SHA256SUMS" in names, "Missing member manifest")

        def data(name):
            return archive.read(PREFIX + name)

        manifest = read_manifest(data("SHA256SUMS"))
        require(set(names) == set(manifest) | {"SHA256SUMS"} and "SHA256SUMS" not in manifest,
                "Archive membership differs from manifest")
        require(REQUIRED <= manifest.keys(), f"Missing {sorted(REQUIRED - manifest.keys())}")
        for n, expected in manifest.items():
            require("tmp" not in PurePosixPath(n).parts and ".lake" not in PurePosixPath(n).parts,
                    f"Unexpected scratch file {n}")
            with archive.open(PREFIX + n) as f:
                require(digest(f) == expected, f"Wrong member SHA-256 for {n}")
            if compare_tree:
                local = ROOT / n
                require(not local.is_symlink() and local.resolve().is_relative_to(ROOT)
                        and file_digest(local) == expected, f"Different working file {n}")

        paper = read_manifest(data("paper/build.sha256"))
        chapters = set(re.findall(r"\\input\{([^{}]+)\}", data("paper/binary-logarithms.tex").decode()))
        require(set(paper) == MAIN | {f"paper/{n}.tex" for n in chapters}, "Wrong chapter list")
        require(paper.items() <= manifest.items(), "Stale paper or driver")
        check_log(data("extra/deterministic.log").decode("utf-8"), manifest.get)
        outputs = {n for n in manifest if n.endswith(".zst")}
        expected = set()
        for proof, key in DIGESTS.items():
            prefix = f"output/{proof}/"
            hashes = read_manifest(data(prefix + "archives.sha256"))
            exports = read_manifest(data(prefix + "exports.sha256"))
            require(exports == read_manifest(data(key)), f"Inconsistent export digests in {proof}")
            require(set(hashes) == {"statement.ndjson.zst", "solve.ndjson.zst"} and
                    set(exports) == {"statement.ndjson", "solve.ndjson"}, "Expected an export pair")
            if folder == proof:
                for leaf, value in hashes.items():
                    expected.add(prefix + leaf)
                    require(manifest.get(prefix + leaf) == value, f"Wrong proof data {proof}/{leaf}")
        require(expected == outputs, f"Wrong proof set in {path.name}")
        if dest:
            # All names and digests have been checked. Refuse to overwrite an existing tree.
            dest.mkdir(parents=True, exist_ok=False)
            for entry, name in zip(archive.infolist(), names, strict=True):
                target = dest / name
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.open(entry) as stream, target.open("xb") as out:
                    digest(stream, out)
                target.chmod((entry.external_attr >> 16) & 0o755)
        common = {k: v for k, v in manifest.items() if k not in expected}
        print(f"{path.name} OK, {len(common)} common files and {len(expected)} compressed exports")
        return common


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*")
    parser.add_argument("--compare-tree", action="store_true", help="compare every member with the checkout")
    parser.add_argument("--all", action="store_true", help="require all four variants")
    parser.add_argument("--extract-to", type=Path, help="unpack one checked ZIP into a new directory")
    args = parser.parse_args()
    paths = args.files
    if not paths:
        folder = ROOT / "output/source"
        items = read_manifest((folder / "SHA256SUMS").read_bytes())
        require(items.keys() <= EXPECTED.keys(), "Unexpected outer manifest entries")
        paths = [folder / name for name in items]
    if args.all:
        require(len(paths) == len(EXPECTED) and {p.name for p in paths} == EXPECTED.keys(),
                "Expected four release archives")
    if args.extract_to and len(paths) != 1:
        parser.error("Name exactly one ZIP with --extract-to")
    common = None
    for path in paths:
        now = check(path, args.compare_tree, args.extract_to)
        if common is not None:
            require(now == common, f"Common files differ in {path}")
        common = now


if __name__ == "__main__":
    main()
