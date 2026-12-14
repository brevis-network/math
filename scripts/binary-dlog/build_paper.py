#!/usr/bin/env python3
"""Build the public pdfLaTeX manuscript from the contents of its submission ZIP.

Works in a standalone binary-logarithms bundle and in the math repository.
Only the entry point and its direct TeX inputs go to Hexagon. The result of
pdfLaTeX is the distributed PDF, without any subsequent PDF transformations.
"""

import argparse
import os
import re
import subprocess
import tempfile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
STANDALONE = (HERE / "binary-logarithms.tex").is_file()
ROOT = HERE.parent if STANDALONE else HERE.parents[1]
SLUG = "A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026"
PAPER = HERE if STANDALONE else ROOT / "preprints" / SLUG
SRC = PAPER if STANDALONE else PAPER / "build"
MAIN = SRC / ("binary-logarithms.tex" if STANDALONE else "main.tex")
PDF = ROOT / "output/pdf/binary-logarithms.pdf" if STANDALONE else PAPER / "paper.pdf"
OUT = ROOT / "output/hexagon" if STANDALONE else ROOT / "dist/binary-dlog"
ZIP = OUT / "hexagon-source.zip"
DIGEST = PAPER / "hexagon-source.sha256"
WORK = ROOT / "tmp/pdfs" if STANDALONE else OUT / "checks"
DATE = (2026, 12, 14, 0, 0, 0)


def source_files():
    chapters = re.findall(r"\\input\{([^{}]+)\}", MAIN.read_text(encoding="utf-8"))
    if not chapters or len(chapters) != len(set(chapters)):
        raise ValueError("Expected distinct TeX chapter names")
    paths = {"main.tex": MAIN}
    for name in sorted(chapters):
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", name) or name == "main":
            raise ValueError(f"Unexpected chapter name {name!r}")
        paths[name+".tex"] = SRC / (name+".tex")
    for path in paths.values():
        if path.is_symlink() or not path.is_file():
            raise FileNotFoundError(path)
        if path != MAIN and re.search(r"\\(?:input|include|documentclass)\b", path.read_text()):
            raise ValueError(f"Expected a chapter without nested inputs in {path}")
    return paths


def make_zip(paths):
    buf = BytesIO()
    with ZipFile(buf, "w") as bundle:
        for name, path in paths.items():
            info = ZipInfo(name, date_time=DATE)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            bundle.writestr(info, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=8)
    data = buf.getvalue()
    with ZipFile(BytesIO(data)) as bundle:
        if bundle.testzip() is not None or bundle.namelist() != list(paths):
            raise ValueError("The submission archive failed its CRC or contents check")
        total = sum(x.file_size for x in bundle.infolist())
        if len(data) > 100*2**20 or len(data)+total > 250*2**20:
            raise ValueError("Source ZIP exceeds the size limits")
    return data


def compile_zip(data):
    WORK.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="binary-dlog-tex-") as dest:
        work = Path(dest)
        with ZipFile(BytesIO(data)) as bundle:
            bundle.extractall(work)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797206400", FORCE_SOURCE_DATE="1",
                   TZ="UTC", TEXMFHOME=str(work / "empty-texmf"))
        for var in ("TEXINPUTS", "TEXMFOUTPUT", "BIBINPUTS"):
            env.pop(var, None)
        with (WORK / "compile.log").open("wb") as log:
            for _ in range(3):
                subprocess.run(["pdflatex", "-no-shell-escape", "-file-line-error",
                                "-halt-on-error", "-interaction=nonstopmode", "main.tex"],
                               cwd=work, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        log = (work / "main.log").read_text(errors="replace")
        defects = re.findall(r"^.*(?:Warning:|Overfull|Missing character:|^!).*$", log, re.MULTILINE)
        if defects:
            raise ValueError("\n".join(defects))
        pdf = work / "main.pdf"
        raw = subprocess.check_output(["pdftotext", "-layout", pdf, "-"]).decode("utf-8")
        pages = raw.split("\f")
        if len(pages) <= 1 or pages[-1].strip() or "??" in raw or "\ufffd" in raw:
            raise ValueError("No pages or unresolved text")
        if not all(p.rstrip().endswith(str(i)) for i, p in enumerate(pages[:-1], 1)):
            raise ValueError("Check page numbering")
        (WORK / "current.txt").write_text(raw, encoding="utf-8")
        print(f"{len(pages)-1} pages compiled from the extracted ZIP.")
        return pdf.read_bytes()


def inspect_links(data):
    from pypdf import PdfReader
    doc = PdfReader(BytesIO(data))
    targets = set(doc.named_destinations)
    urls = set()
    count = 0
    if doc.metadata.author != "Kaiyi Zhang" or not doc.outline:
        raise ValueError("Unexpected author or empty outline")
    for page in doc.pages:
        for ref in page.get("/Annots", []):
            annotation = ref.get_object()
            if annotation.get("/Subtype") != "/Link":
                continue
            action = annotation.get("/A", {})
            url = action.get("/URI")
            if url:
                if not url.startswith("https://"):
                    raise ValueError(url)
                urls.add(url)
            dest = action.get("/D", annotation.get("/Dest"))
            if isinstance(dest, str) and dest not in targets:
                raise ValueError(f"Missing link target {dest}")
            count += 1
    print(f"{len(targets)} named destinations, {count} links, {len(urls)} distinct external URLs.")


def verify_or_write(path, content, check):
    if check:
        if path.read_bytes() != content:
            raise ValueError(f"Different build of {path}. Check the source files and tool versions.")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(path.suffix+".partial")
        tmp.write_bytes(content)
        tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the archived PDF and digests")
    parser.add_argument("--links", action="store_true", help="also check metadata and link targets with pypdf")
    parser.add_argument("--render", action="store_true", help="render page previews with Poppler and ImageMagick")
    args = parser.parse_args()
    paths = source_files()
    archive = make_zip(paths)
    data = compile_zip(archive)
    if args.links:
        inspect_links(data)
    verify_or_write(PDF, data, args.check)
    checksum = f"{sha256(archive).hexdigest()}  {ZIP.name}\n".encode()
    verify_or_write(DIGEST, checksum, args.check)
    if args.check:
        if ZIP.exists():
            verify_or_write(ZIP, archive, True)
    else:
        verify_or_write(ZIP, archive, False)
    if STANDALONE:
        names = [Path(__file__).resolve(), *paths.values(), PDF]
        digest = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                         for p in sorted(names)).encode("utf-8")
        verify_or_write(PAPER / "build.sha256", digest, args.check)
    if args.render:
        folder = WORK / "publication-preview"
        folder.mkdir(parents=True, exist_ok=True)
        for pattern in ("p-*.png", "sheet*.jpg"):
            for prev in folder.glob(pattern):
                prev.unlink()
        subprocess.run(["pdftoppm", "-png", "-r", "105", PDF, folder / "p"], check=True)
        pages = sorted(folder.glob("p-*.png"))
        for i in range(0, len(pages), 4):
            subprocess.run(["montage", *pages[i:i+4], "-tile", "2x2",
                            "-geometry", "604x860+5+5", "-background", "#E2E7EA",
                            folder / f"sheet{1+i//4:02}.jpg"], check=True)
        print(f"Rendered {len(pages)} pages.")
    print(sha256(data).hexdigest(), PDF.relative_to(ROOT))
    print(sha256(archive).hexdigest(), ZIP.name, f"({len(paths)} TeX files)")


if __name__ == "__main__":
    main()
