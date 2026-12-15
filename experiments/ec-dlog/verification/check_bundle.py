"""Check consistency of the manuscript, local links and saved verification logs.

This does not invoke Lean, rerun samples or verify the mathematics.
"""

from collections import Counter
from pathlib import Path
import re

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent.parent


def require(test, message):
    if not test:
        raise SystemExit(message)


def check_modules():
    formal = ROOT / "formal"
    modules = sorted((formal / "ECIdentity").glob("*.lean"))
    sources = modules + [formal / "ECIdentity.lean"]
    wanted = {f"ECIdentity.{f.stem}" for f in modules}
    imports = re.findall(r"^import (ECIdentity\.\w+)$", sources[-1].read_text(), re.M)
    require(set(imports) == wanted and len(imports) == len(wanted),
            f"Check the umbrella imports: {set(imports) ^ wanted}")
    names = {f.stem for f in modules}
    guide = (formal / "README.md").read_text()
    listed = set(re.findall(r"\(ECIdentity/(\w+)\.lean\)", guide))
    require(names == listed, f"Check Lean module guide: {names ^ listed}")
    appendix = (ROOT / "paper/checks.tex").read_text()
    paper = set(re.findall(r"\\texttt\{([A-Z]\w*)\}", appendix))
    require(names == paper, f"Check Lean module list in the paper: {names ^ paper}")
    report_count = sum(len(re.findall(r"^#print axioms ", f.read_text(), re.M)) for f in sources)
    log = (ROOT / "verification/lean.log").read_text()
    require(f"PASS: {report_count} audited axiom reports, no additional axioms" in log,
            "The declaration report count in lean.log does not match the source")
    audit = re.findall(r"^Module audit (ECIdentity\.\w+) (\d+) constants (\d+) theorem entries", log, re.M)
    require({m for m, _, _ in audit} == wanted and len(audit) == len(wanted),
            "The compiled declaration audit has a different set of modules")
    total = sum(int(c) for _, c, _ in audit)
    theorems = sum(int(t) for _, _, t in audit)
    summary = f"{len(audit)} modules, {total} constants, {theorems} theorem entries"
    require(f"Kernel declaration audit passed for {summary}" in log, "Inconsistent audit totals")
    print(f"Lean log: {summary}, {report_count} named reports")


def check_samples():
    names = {f.stem for f in (ROOT / "checks").glob("*.py")}
    log = (ROOT / "verification/samples.log").read_text()
    blocks = re.findall(r"^=== (\w+) ===$", log, re.M)
    require(names == set(blocks) and len(names) == len(blocks), "Incomplete sample log")
    require(log.rstrip().endswith(f"PASS: {len(names)} fixed-sample checks"), "No sample success record")
    doc = (ROOT / "paper/checks.tex").read_text()
    labels = set(re.findall(r"\\texttt\{([a-z_]+)\} &", doc.replace(r"\_", "_")))
    require(labels == names, f"Check sample table: {labels ^ names}")
    print(f"Sample log and manuscript: {len(names)} modules")


def check_markdown():
    docs = [ROOT / "README.md", ROOT / "SHORT_PROOF.md", ROOT / "formal/README.md"]
    docs.extend(sorted((ROOT / "notes").glob("*.md")))
    count = 0
    for path in docs:
        body = path.read_text()
        for href in re.findall(r"\[[^\]]+\]\(([^()\s]+)\)", body):
            if "://" in href or href.startswith("#"):
                continue
            target = path.parent / href.split("#")[0]
            require(target.exists(), f"Broken link in {path.name}: {href}")
            count += 1
    print(f"Markdown: {len(docs)} files, {count} local links")


def check_paper():
    folder = ROOT / "paper"
    main = (folder / "main.tex").read_text()
    parts = re.findall(r"\\input\{(\w+)\}", main)
    require(set(parts) == {p.stem for p in folder.glob("*.tex")} - {"main"}, "Mismatch in source order")
    body = "\n".join((folder / f"{p}.tex").read_text() for p in parts)
    labels = re.findall(r"\\label\{([^}]+)\}", body)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", body))
    require(len(labels) == len(set(labels)), "Duplicate TeX labels")
    require(refs <= set(labels), f"Missing labels: {refs - set(labels)}")
    bib = set(re.findall(r"\\bibitem\{([^}]+)\}", body))
    citations = {y for x in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body) for y in x.split(",")}
    require(bib == citations, f"Mismatched citations: {bib ^ citations}")
    print(f"TeX: {len(parts)} included sources, {len(labels)} labels, {len(bib)} bibliography entries")

    path = ROOT / "output/pdf/elliptic-discrete-logarithms.pdf"
    pdf = PdfReader(path)
    dests = pdf.named_destinations
    require(len(pdf.pages) > 0 and pdf.outline, "Empty PDF or no PDF outline")
    actions = Counter()
    pages = len(pdf.pages)
    for i, page in enumerate(pdf.pages, 1):
        for link in page.get("/Annots", []):
            entry = link.get_object()
            if entry.get("/Subtype") != "/Link":
                continue
            action = entry["/A"]
            kind = action["/S"]
            actions[kind] += 1
            if kind == "/GoTo":
                dst = action["/D"]
                require(isinstance(dst, str) and dst in dests, f"Broken PDF destination {dst} on page {i}")
                number = pdf.get_destination_page_number(dests[dst])
                require(number is not None and 0 <= number < pages, f"Nonexistent target page for {dst}")
            elif kind == "/URI":
                require(action["/URI"].startswith("https://"), f"Unexpected link on page {i}")
            else:
                raise SystemExit(f"Unexpected PDF action: {kind}")
    print(f"PDF: {pages} pages, {actions['/GoTo']} internal links, {actions['/URI']} external links")


if __name__ == "__main__":
    check_samples()
    check_markdown()
    check_paper()
    check_modules()
    print("PASS: bundle consistency")
