#!/usr/bin/env python3
"""Check the stored evidence and assemble the four public release files locally."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
NAME = "ec-dlog-sqrt12"
PAPER = ROOT / "preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026"
LEAN = ROOT / "lean" / NAME
EXAMPLES = ROOT / "experiments" / NAME
DIST = ROOT / "dist" / NAME
RUNS = ("net", "spheres", "tate", "cones", "lift", "locality", "gaussian")
SOURCES = (
    "LICENSE",
    "README.zh.md",
    "RateSqrtTwelve.lean",
    "LocalTape.lean",
    "lean-verification.txt",
    "AgainstV1.lean",
    "v1-interface.txt",
    "declarations.txt",
)
MODULES = ("RateSqrtTwelve", "LocalTape", "AgainstV1")
EXPECTED = {
    "ECIdentity.Rate": (211, 175),
    "LocalTape": (101, 68),
    "RateSqrtTwelve": (73, 46),
    "AgainstV1": (2, 2),
}


def digest(data):
    return sha256(data).hexdigest()


def sums(entries):
    return "".join(f"{digest(data)}  {name}\n" for name, data in entries.items()).encode()


def check_manifest(base, manifest):
    seen = set()
    for row in manifest.read_text(encoding="utf-8").splitlines():
        h, name = row.split("  ", 1)
        path = base / name
        if (
            name in seen
            or not path.resolve().is_relative_to(base.resolve())
            or path.is_symlink()
            or not path.is_file()
            or digest(path.read_bytes()) != h
        ):
            raise SystemExit(f"Manifest mismatch for {name}")
        seen.add(name)
    if not seen:
        raise SystemExit("Empty manifest")
    print(f"Checked {len(seen)} files against {manifest.relative_to(ROOT)}")


def check_records():
    check_manifest(PAPER, PAPER / "SHA256SUMS.txt")
    check_manifest(ROOT, Path(__file__).with_name("sources.sha256"))
    v1 = LEAN.parent / "ec-dlog-lean"
    rate = LEAN / "ECIdentity/Rate.lean"
    if rate.read_bytes() != (v1 / "formal/ECIdentity/Rate.lean").read_bytes():
        raise SystemExit("Unexpected ECIdentity.Rate source")
    for name in ("lean-verification.txt", "v1-interface.txt", "declarations.txt"):
        report = (LEAN / name).read_text(encoding="utf-8")
        with_interface = name != "lean-verification.txt"
        roots = MODULES if with_interface else MODULES[:2]
        sources = {stem: LEAN / f"{stem}.lean" for stem in roots}
        sources["ECIdentity.Rate"] = rate
        if with_interface:
            sources["ECSolve.Specification"] = v1 / "certified/ECSolve/Specification.lean"
        for stem, path in sources.items():
            if f"{stem} SHA-256 {digest(path.read_bytes())}" not in report:
                raise SystemExit(f"Missing digest of {stem} from {name}")
        if report.count("depends on axioms:") != (19 if with_interface else 17):
            raise SystemExit(f"Unexpected entry count in {name}")
        if not all(f"replaying {stem}\n" in report for stem in roots) or "PASS  " not in report:
            raise SystemExit(f"Incomplete replay in {name}")
        if name == "declarations.txt":
            for stem, (total, thms) in EXPECTED.items():
                if f"Audit {stem} {total} constants {thms} theorem entries" not in report:
                    raise SystemExit(f"Incomplete declaration audit for {stem}")
        elif "replaying BothChecks with --fresh" not in report:
            raise SystemExit(f"Incomplete fresh replay in {name}")
    print("Stored Lean reports match their source hashes and counts. Use check-lean to recompile.")


def run_examples(verbose):
    outputs = []
    with TemporaryDirectory(prefix="sphere-examples-") as tmp:
        for test in RUNS:
            filename = f"check_{test}.py"
            flags = "-IB" if test == "gaussian" else "-IBS"
            proc = subprocess.run(
                [sys.executable, flags, str(EXAMPLES / filename)],
                cwd=tmp,
                check=True,
                stdout=subprocess.PIPE,
                text=True,
            )
            outputs.append(f"\n{filename}\n{proc.stdout}")
            if verbose:
                print(outputs[-1], end="", flush=True)
    if "".join(outputs) != (EXAMPLES / "finite-tests.txt").read_text(encoding="utf-8"):
        raise SystemExit("Finite tests differ from the recorded transcript")
    print("All seven groups of finite checks match the recorded transcript.")


def checks_archive():
    parts = {n: (LEAN / n).read_bytes() for n in SOURCES}
    # Public tree separates Lean and finite examples. The download is self-contained.
    parts["README.zh.md"] = parts["README.zh.md"].replace(
        b"](../../experiments/ec-dlog-sqrt12/", b"]("
    )
    parts["finite-tests.txt"] = (EXAMPLES / "finite-tests.txt").read_bytes()
    parts["check_rate.py"] = (LEAN / "check_rate.py").read_bytes()
    for test in RUNS:
        file = f"check_{test}.py"
        parts[file] = (EXAMPLES / file).read_bytes()
    parts["ECIdentity/Rate.lean"] = (LEAN / "ECIdentity/Rate.lean").read_bytes()
    parts["SHA256SUMS"] = sums(parts)
    buf = BytesIO()
    folder = "sqrt12-checks/"
    with ZipFile(buf, "w") as z:
        for name, data in parts.items():
            info = ZipInfo(folder + name, date_time=(2026, 12, 16, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(buf) as z:
        if z.testzip() or any(z.read(folder + n) != data for n, data in parts.items()):
            raise SystemExit("Invalid supplement ZIP")
    return buf.getvalue()


def package():
    files = {
        NAME + ".pdf": (PAPER / "paper.pdf").read_bytes(),
        "hexagon-source.zip": (PAPER / "hexagon-source.zip").read_bytes(),
        "proof-checks.zip": checks_archive(),
        "cost-guide.html": (PAPER / "cost-guide.html").read_bytes(),
    }
    files["SHA256SUMS.txt"] = sums(files)
    DIST.mkdir(exist_ok=True, parents=True)
    for name, data in files.items():
        (DIST / name).write_bytes(data)
    print("Release files written to", DIST.relative_to(ROOT))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "examples", "package"))
    args = parser.parse_args()
    if args.action != "examples":
        check_records()
    run_examples(args.action == "examples")
    if args.action == "package":
        package()
