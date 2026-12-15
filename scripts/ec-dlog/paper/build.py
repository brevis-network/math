"""Typeset the mathematics with XeLaTeX, add running furniture in ReportLab."""
from pathlib import Path
from io import BytesIO
import os
import subprocess
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORK = ROOT / "tmp" / "pdfs"
OUT = ROOT / "output" / "pdf" / "elliptic-discrete-logarithms.pdf"


def page_furniture(width, height, index, count):
    block = BytesIO()
    c = Canvas(block, pagesize=(width, height), invariant=1, pageCompression=1)
    left = 26 * 72 / 25.4
    right = width - left
    if index > 1:
        c.setFillColor(HexColor("#33546B"))
        c.setFont("Helvetica-Bold", 8.4)
        c.drawString(left, height - 43, "ELLIPTIC CURVES   /   DISCRETE LOGARITHMS")
        c.setFont("Helvetica", 8.4)
        c.drawRightString(right, height - 43, "RESEARCH DRAFT     14 DEC 2026")
        c.setStrokeColor(HexColor("#A6C6C4"))
        c.setLineWidth(0.55)
        c.line(left, height - 49, right, height - 49)
    c.setFillColor(HexColor("#3C5565"))
    c.setFont("Helvetica", 8.8)
    c.drawCentredString(width / 2, 39, f"{index}    /    {count}")
    c.showPage()
    c.save()
    block.seek(0)
    return PdfReader(block).pages[0]


def main():
    WORK.mkdir(exist_ok=True, parents=True)
    OUT.parent.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = "1797177600"
    env["FORCE_SOURCE_DATE"] = "1"
    previous = None
    for _ in range(4):
        call = subprocess.run(["xelatex", "-no-shell-escape", "-halt-on-error",
                               "-file-line-error", "-interaction=nonstopmode",
                               f"-output-directory={WORK}", "main.tex"],
                              env=env, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = call.stdout.decode("utf-8", errors="replace")
        if call.returncode:
            raise SystemExit(log[-4500:])
        state = (WORK / "main.aux").read_bytes()
        if state == previous:
            break
        previous = state
    else:
        raise SystemExit("Reference labels did not stabilize")
    diagnostics = (WORK / "main.log").read_text(errors="replace")
    for line in log.splitlines():
        if "Overfull" in line or "Warning" in line or "Missing character" in line:
            print(line)
    if any(flag in diagnostics for flag in ("Overfull", "Missing character",
                                         "undefined references", "undefined citations",
                                         "multiply defined", "Rerun to get")):
        raise SystemExit("See main.log for unresolved layout or reference issues")
    source = PdfReader(WORK / "main.pdf")
    writer = PdfWriter(clone_from=source)
    for i, page in enumerate(writer.pages, 1):
        overlay = page_furniture(float(page.mediabox.width), float(page.mediabox.height),
                                 i, len(writer.pages))
        page.merge_page(overlay)
        page.compress_content_streams()
    writer.add_metadata({"/Creator": "XeLaTeX and ReportLab",
                         "/Producer": "ReportLab and pypdf"})
    temp = WORK / "compiled.pdf"
    writer.write(temp)
    temp.replace(OUT)
    print(f"{len(writer.pages)} pages, {OUT.stat().st_size:,} bytes")


if __name__ == "__main__":
    main()
