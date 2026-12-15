#!/usr/bin/env python3
"""Create the submission archive and build exclusively from its root-level TeX files."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
LOCAL = (HERE / "tex/main.tex").is_file()
ROOT = HERE.parent if LOCAL else HERE.parents[1]
PAPER = HERE if LOCAL else ROOT / "preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026"
SOURCES = HERE / "tex" if LOCAL else PAPER / "build"
OUTPUT = ROOT / "output/hexagon" if LOCAL else PAPER
CHECKS = ROOT / ("tmp/pdfs/hexagon" if LOCAL else "dist/ec-dlog/build")
PDF = ROOT / "output/pdf/elliptic-discrete-logarithms-en.pdf" if LOCAL else PAPER / "paper.pdf"
ARCHIVE = OUTPUT / "hexagon-source.zip"
DIGEST = OUTPUT / "hexagon-source.sha256"
TITLE = "A deterministic subexponential algorithm for elliptic curve discrete logarithms"
AFFILIATION = "Tsinghua University"


def read_sources():
    tex = (SOURCES / "main.tex").read_text(encoding="utf-8")
    chapters = re.findall(r"^\\input\{([^{}]+)\}", tex, re.M)
    if not chapters or len(chapters) != len(set(chapters)) or "main" in chapters:
        raise ValueError("Invalid chapter list")
    if not all(re.fullmatch("[a-z]+", x) for x in chapters):
        raise ValueError("Unsupported input name")
    names = ["main.tex"] + [x+".tex" for x in chapters]
    if set(names) != {p.name for p in SOURCES.glob("*.tex")}:
        raise ValueError("Unexpected or missing sources")
    data = {}
    for name in names:
        path = SOURCES / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Unexpected source {path}")
        blob = path.read_bytes()
        body = blob.decode("utf-8")
        if name != "main.tex" and re.search(r"\\(?:input|include|documentclass)\b", body):
            raise ValueError(f"Nested inputs in {name}")
        if re.search(r"\\(?:write18|openout|includegraphics|bibliography|immediate|directlua)\b", body):
            raise ValueError(f"External input or output in {name}")
        data[name] = blob
    if r"\title{" + TITLE + "}" not in tex or r"\author{Kaiyi Zhang}" not in tex:
        raise ValueError("Title or author mismatch")
    if r"\newcommand{\affiliation}{" + AFFILIATION + "}" not in tex:
        raise ValueError("Author affiliation mismatch")
    content = b"\n".join(data.values()).decode("utf-8")
    labels = re.findall(r"\\label\{([^{}]+)\}", content)
    references = set(re.findall(r"\\(?:eq)?ref\{([^{}]+)\}", content))
    if len(labels) != len(set(labels)) or references - set(labels):
        raise ValueError(f"Duplicate labels or missing references {references - set(labels)}")
    cites = {key for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", content)
             for key in group.split(",")}
    bibliography = re.findall(r"\\bibitem\{([^}]+)\}", content)
    if len(bibliography) != len(set(bibliography)) or cites != set(bibliography):
        raise ValueError(f"Bibliography mismatch {cites ^ set(bibliography)}")
    print(f"TeX checks passed for {len(data)} files, {len(labels)} labels and {len(cites)} references")
    return data


def make_zip(data):
    memory = io.BytesIO()
    with ZipFile(memory, "w") as out:
        for name, blob in data.items():
            info = ZipInfo(name, date_time=(2026, 12, 15, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            out.writestr(info, blob, compress_type=ZIP_DEFLATED, compresslevel=9)
    return memory.getvalue()


def validate_archive(archive, data):
    with ZipFile(io.BytesIO(archive)) as bundle:
        if bundle.testzip() is not None or bundle.namelist() != list(data):
            raise ValueError("Archive integrity failure or unexpected files")
        if not all(bundle.read(name) == payload for name, payload in data.items()):
            raise ValueError("The archive does not match the TeX files")
        raw = sum(x.file_size for x in bundle.infolist())
    if len(archive) > 100*2**20 or raw + len(archive) > 250*2**20:
        raise ValueError("Archive exceeds the upload limits")
    print(f"Archive verified, {len(archive):,} bytes compressed and {raw:,} uncompressed")


def build(archive):
    CHECKS.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="ec-dlog-tex-") as tmp:
        folder = Path(tmp)
        with ZipFile(io.BytesIO(archive)) as bundle:
            bundle.extractall(folder)
        env = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1797292800",
                   FORCE_SOURCE_DATE="1", TEXMFHOME=str(folder / "empty-texmf"))
        for name in ("TEXINPUTS", "TEXMFOUTPUT", "BIBINPUTS", "TEXFORMATS"):
            env.pop(name, None)
        cmd = ["pdflatex", "-no-shell-escape", "-file-line-error",
               "-halt-on-error", "-interaction=nonstopmode", "main.tex"]
        previous = None
        for pass_number in range(1, 4):
            result = subprocess.run(cmd, cwd=folder, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            transcript = result.stdout.decode("utf-8", errors="replace")
            (CHECKS / f"pass-{pass_number}.log").write_bytes(result.stdout)
            if result.returncode:
                raise SystemExit(transcript[-3500:])
            pdf = (folder / "main.pdf").read_bytes()
            if pass_number == 3 and previous != pdf:
                raise ValueError("Last two PDF builds did not stabilize")
            previous = pdf
        warnings = [line for line in transcript.splitlines()
                    if re.search(r"(Warning:|Overfull|Underfull|Undefined control|Missing character)", line)]
        if warnings:
            raise ValueError("\n".join(warnings))
        pages = re.search(r"Output written on main\.pdf \((\d+) pages", transcript)
        if not pages:
            raise ValueError("Missing pdfLaTeX page count")
        print(f"Built {pages[1]} pages from the ZIP in a clean directory")
        return pdf


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="Verify the local files without changing them")
    parser.add_argument("--source-only", action="store_true",
                        help="Only handle the source ZIP and its checksum")
    options = parser.parse_args()
    data = read_sources()
    archive = ARCHIVE.read_bytes() if options.check else make_zip(data)
    validate_archive(archive, data)
    record = (digest(archive)+"  "+ARCHIVE.name+"\n").encode("ascii")
    if options.check and record != DIGEST.read_bytes():
        raise ValueError("Archive SHA-256 does not match")
    products = {ARCHIVE: archive, DIGEST: record}
    if LOCAL:
        products.update({OUTPUT / "source" / name: payload for name, payload in data.items()})
    if not options.source_only:
        products[PDF] = build(archive)
    for path, blob in products.items():
        if options.check:
            if path.read_bytes() != blob:
                raise ValueError(f"Byte mismatch for {path}. For the PDF check the TeX distribution.")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(blob)
    for path in (ARCHIVE, PDF):
        if path in products:
            print(digest(products[path]), path.relative_to(ROOT))
    print("PASS")


if __name__ == "__main__":
    main()
