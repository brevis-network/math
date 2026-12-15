#!/usr/bin/env python3
"""Check the fixed examples and the stored record. No full Sage or Lean replay here."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

from pypdf import PdfReader
from assemble import ROOT, restore
from build_paper import PAPER, PDF, TITLE


def require(test, message):
    if not test:
        raise SystemExit(message)


def text(path):
    return path.read_text(encoding="utf-8")


def check_record(work):
    entries = text(work / "verification/SHA256SUMS").splitlines()
    require(len(entries) == 145, "Unexpected frozen manifest size")
    for item in entries:
        checksum, name = item.split("  ", 1)
        path = work / name
        require(path.resolve().is_relative_to(work) and sha256(path.read_bytes()).hexdigest() == checksum,
                f"Frozen file mismatch for {name}")
    report = subprocess.check_output([sys.executable, "-B", "verification/check_bundle.py"], cwd=work)
    require(report == (work / "verification/bundle.log").read_bytes(), "Original consistency log differs")
    base = text(work / "verification/lean.log")
    extra = text(work / "research/verify.log")
    expected = {p.stem for p in (work / "research").glob("test_*.py")}
    seen = re.findall(r"^Reproduced (test_\w+)\.log$", extra, re.M)
    require(len(seen) == 95 and set(seen) == expected and extra.endswith("PASS\n"),
            "Supplementary transcripts do not cover all 95 fixed-sample programs")
    require(all((work / "research" / (x+".log")).stat().st_size for x in seen), "Empty transcript")
    print("Frozen hashes and transcripts verified for 22 original and 95 supplementary examples")
    fmt = r"^Module audit ECIdentity\.(\w+) (\d+) constants (\d+) theorem entries$"
    unique = set()
    for log, totals, directories in (
        (base, (64, 7479, 5634, 2202), ["formal/ECIdentity"]),
        (extra, (41, 1930, 1679, 961), ["research", "roadmap"]),
    ):
        records = re.findall(fmt, log, re.M)
        files = [f for d in directories for f in (work / d).glob("*.lean")]
        if log is extra:
            files.append(work / "formal/ECIdentity/Rate.lean")
        names = {name for name, _, _ in records}
        require(names == {p.stem for p in files} and len(names) == len(records), "Module list differs")
        reports = sum(len(re.findall(r"^#print axioms ", text(f), re.M)) for f in files)
        actual = (len(records), sum(int(r[1]) for r in records), sum(int(r[2]) for r in records), reports)
        require(actual == totals, f"Unexpected audit counts {actual}")
        require("Kernel declaration audit passed for %d modules, %d constants, %d theorem entries" %
                actual[:3] in log, "Missing kernel audit summary")
        if log is extra:
            counts = re.findall(r"^Verified (\d+) named reports\.", log, re.M)
            require(sum(map(int, counts)) == reports and unique & names == {"Rate"},
                    "Unexpected supplementary report count or module overlap")
        else:
            require(f"PASS: {reports} audited axiom reports, no additional axioms" in log,
                    "Missing original audit summary")
        unique.update(names)
    require(len(unique) == 104, "Distinct audit count")
    print("Stored Lean audits cover 104 distinct modules, sharing Rate")
    pdfs = sorted((work / "output/pdf").glob("*.pdf"))
    require(len(pdfs) == 14, "Expected the original paper and 13 supplements")
    print("Chinese research record includes 14 PDFs")


def check_pdf():
    doc = PdfReader(PDF, strict=True)
    require(doc.metadata.title == TITLE and doc.metadata.author == "Kaiyi Zhang", "PDF metadata")
    require(len(doc.pages) == 40, "Unexpected English PDF length")

    def flatten(outline):
        for entry in outline:
            if isinstance(entry, list):
                yield from flatten(entry)
            else:
                yield entry

    bookmarks = list(flatten(doc.outline))
    require(len(bookmarks) == 57, "Unexpected number of bookmarks")
    for entry in bookmarks:
        require(0 <= doc.get_destination_page_number(entry) < len(doc.pages), "Bookmark out of range")
    destinations = doc.named_destinations
    counts = Counter()
    for i, page in enumerate(doc.pages, 1):
        body = page.extract_text()
        require(len(body.strip()) > 1000 and "??" not in body, f"Inspect page {i}")
        for link in page.get("/Annots", []):
            obj = link.get_object()
            require(obj["/Subtype"] == "/Link", "Unexpected annotation")
            action = obj["/A"]
            method = action["/S"]
            counts[method] += 1
            if method == "/GoTo":
                target = action["/D"]
                require(target in destinations, f"Broken link on page {i}")
                require(0 <= doc.get_destination_page_number(destinations[target]) < len(doc.pages),
                        f"Internal target out of range on page {i}")
            else:
                require(method == "/URI" and action["/URI"].startswith("https://"),
                        f"Unexpected PDF action on page {i}")
    require(counts["/GoTo"] and counts["/URI"], "Expected internal links and citations")
    print(f"English paper has {len(doc.pages)} pages, {len(bookmarks)} bookmarks, "
          f"{counts['/GoTo']} internal and {counts['/URI']} external link annotations")


def examples():
    experiment = ROOT / "experiments/ec-dlog"
    result = subprocess.check_output([sys.executable, "-B", str(experiment / "paper_examples.py")])
    require(result == (experiment / "paper-examples.txt").read_bytes(), "Printed examples differ")
    rows = result.decode().splitlines()[1:5]
    paper = text(PAPER / "build/nets.tex")
    for row in rows:
        require("&".join(row.split()) in re.sub(r"\s", "", paper), "Table in the paper differs")
    print("Recomputed the three examples with the Python standard library")


if __name__ == "__main__":
    examples()
    check_pdf()
    check_record(restore())
    print("PASS")
