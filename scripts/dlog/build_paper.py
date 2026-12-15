"""Compile the pdfLaTeX sources as they will appear in the submission archive."""

import argparse
from calendar import timegm
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import os
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPER = ROOT / "preprints" / (
    "Deterministic-discrete-logarithms-in-finite-fields-via-"
    "lattice-Gaussian-sums-December-13-2026"
)
STAMP = (2026, 12, 16, 0, 0, 0)
PDF = PAPER / "paper.pdf"
SOURCE_HASH = PAPER / "hexagon-source.sha256"
SUBMISSION = ROOT / "dist" / HERE.name / "hexagon-source.zip"


def archive():
    """Package the flat TeX source tree in a fixed order with a fixed timestamp."""
    sources = PAPER / "build"
    files = sorted(sources.glob("*.tex"), key=lambda f: (f.name != "main.tex", f.name))
    if not files or files[0].name != "main.tex":
        raise FileNotFoundError("The source directory must contain main.tex")
    buf = BytesIO()
    with ZipFile(buf, "w") as bundle:
        for path in files:
            info = ZipInfo(path.name, date_time=STAMP)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = ZIP_DEFLATED
            bundle.writestr(info, path.read_bytes())
    return buf.getvalue()


def compile_paper(source_zip):
    with TemporaryDirectory(prefix="dlog-paper-") as tmp:
        work = Path(tmp)
        with ZipFile(BytesIO(source_zip)) as bundle:
            bundle.extractall(work)
        env = os.environ.copy()
        env.update(SOURCE_DATE_EPOCH=str(timegm(STAMP)), FORCE_SOURCE_DATE="1",
                   TEXMFHOME=str(work / "empty-texmf"))
        for _ in range(3):
            result = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-file-line-error", "-halt-on-error", "main.tex"],
                cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(result.stdout.decode(errors="replace"))
        log = (work / "main.log").read_text(errors="replace")
        problems = re.findall(
            r"^.*(?:Overfull|Missing character:|undefined references|"
            r"undefined citations|Rerun to get|multiply defined|"
            r"has been referenced but does not exist).*$", log, re.MULTILINE
        )
        if problems:
            raise SystemExit("\n".join(problems))
        return (work / "main.pdf").read_bytes()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true",
                     help="Compare with the committed PDF. Requires the same TeX environment.")
    args = cli.parse_args()
    data = archive()
    document = compile_paper(data)
    checksum = f"{sha256(data).hexdigest()}  {SUBMISSION.name}\n".encode("ascii")
    if args.check:
        if not SOURCE_HASH.is_file() or SOURCE_HASH.read_bytes() != checksum:
            raise SystemExit("The source ZIP differs from the recorded SHA-256 digest.")
        if SUBMISSION.exists() and SUBMISSION.read_bytes() != data:
            raise SystemExit("The local ZIP is stale. Rebuild it with make RESULT=dlog paper.")
        if not PDF.is_file() or document != PDF.read_bytes():
            raise SystemExit("PDF differs. Check the TeX distribution, fonts and source files.")
        print("The source ZIP matches its digest and the rebuilt PDF is byte-identical.")
    else:
        SUBMISSION.parent.mkdir(parents=True, exist_ok=True)
        SUBMISSION.write_bytes(data)
        SOURCE_HASH.write_bytes(checksum)
        PDF.write_bytes(document)
    print(sha256(document).hexdigest(), PDF.relative_to(ROOT))
    print(sha256(data).hexdigest(), SUBMISSION.relative_to(ROOT))


if __name__ == "__main__":
    main()
