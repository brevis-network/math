"""Produce the separate research supplement from the two mathematical notes."""
from io import BytesIO
from pathlib import Path
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "output/pdf/elliptic-window-supplement.pdf"
WORK = ROOT / "tmp/pdfs/supplement"
TITLE = "用短区间递归降低椭圆曲线离散对数的时间常数"
PARTS = [
    ("第一部分", "整仿射窗口的联合求和", "joint-windows.md"),
    ("第二部分", "特征三的同时有理提升", "ternary.md"),
    ("第三部分", "特征二、验证与适用范围", "closing.tex"),
]


def note(file):
    text = (HERE / file).read_text()
    text = text.replace("**证明。**", "**证明**　")
    text = text.split("\n", 1)[1]
    text = re.sub(r"\[([^\[\]\n$]+)\]\((?!https?://)[^()\n]+\)", r"\1", text)
    tex = subprocess.run(["pandoc", "-f", "markdown+tex_math_dollars-smart",
                          "-t", "latex", "--wrap=none", "--fail-if-warnings"],
                         check=True, input=text, text=True, capture_output=True).stdout
    tex = re.sub(r"\\hypertarget\{[^}]*\}\{%\s*\\((?:sub)*)section\{(.*?)\}\\label\{[^}]*\}\}",r"\\\1section*{\2}",tex)
    tex = re.sub(r"\\((?:sub)*)section\{(.*?)\}\\label\{[^}]*\}", r"\\\1section*{\2}", tex)
    assert not re.search(r"\\(?:sub)*section\{",tex)
    if file == "ternary.md":
        assert r"\([0,r)\)" in tex
    assert r"\href{.." not in tex
    for w in ("0.16", "0.59", "0.25"):
        tex = tex.replace("0.3333", w, 1)
    return tex


def render():
    shared = (ROOT / "paper/main.tex").read_text().split(r"\input{intro}",1)[0]
    shared = shared.replace(r"\usepackage{unicode-math}",
                            r"""\usepackage{calc,graphicx}
\usepackage{unicode-math}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\makeatletter
\def\maxwidth{\ifdim\Gin@nat@width>\linewidth\linewidth\else\Gin@nat@width\fi}
\makeatother""")
    shared = re.sub(r"\\hypersetup\{pdftitle=.*", "", shared)
    shared = shared.replace(r"\begin{document}", r"""\hypersetup{pdftitle={用短区间递归降低椭圆曲线离散对数的时间常数},pdfauthor={研究补充稿},pdfsubject={有限域椭圆曲线、格高斯和与特征三的有理提升}}
\begin{document}""")
    shared = shared.replace("10.65pt}{16.1pt", "10.4pt}{15.8pt")
    parts = [shared, (HERE / "opening.tex").read_text()]
    for idx,(num,title,file) in enumerate(PARTS,1):
        parts.append(r"""\clearpage
\pdfbookmark[0]{%s　%s}{part%d}
\noindent\sectionmarktext{%s}\par
\vspace{4pt}
\noindent{\Large\bfseries\sffamily\color{navy}%s}\par
\vspace{4pt}
\noindent{\color{rulecol}\rule{\linewidth}{0.6pt}}\par
""" % (num,title,idx,num,title))
        parts.append(note(file) if file.endswith(".md") else (HERE/file).read_text())
    parts.append(r"\end{document}")
    (WORK/"supplement.tex").write_text("\n".join(parts))
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797206400", FORCE_SOURCE_DATE="1")
    for _ in range(2):
        p = subprocess.run(["xelatex", "-no-shell-escape", "-interaction=nonstopmode",
                            "-halt-on-error", "-file-line-error","supplement.tex"],
                           cwd=WORK, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            raise SystemExit(p.stdout.decode(errors="replace")[-2700:])


def marks(w,h,i,n, heading="ELLIPTIC CURVES   /   LATTICE SUMS", edition="RESEARCH SUPPLEMENT     14 DEC 2026"):
    io=BytesIO()
    c=Canvas(io, pagesize=(w,h), invariant=1)
    left = 26 * 72 / 25.4
    if i>1:
        c.setFillColor(HexColor("#33546B"))
        c.setFont("Helvetica-Bold",8.1)
        c.drawString(left,h-43,heading)
        c.setFont("Helvetica",8.1)
        c.drawRightString(w-left,h-43,edition)
        c.setStrokeColor(HexColor("#A6C6C4"))
        c.setLineWidth(0.55)
        c.line(left,h-49,w-left,h-49)
    c.setFillColor(HexColor("#3C5565"))
    c.setFont("Helvetica",8.8)
    c.drawCentredString(w/2,39,f"{i}    /    {n}")
    c.save()
    io.seek(0)
    return PdfReader(io).pages[0]


if __name__=="__main__":
    WORK.mkdir(exist_ok=True, parents=True)
    OUT.parent.mkdir(exist_ok=True, parents=True)
    render()
    doc=PdfReader(WORK/"supplement.pdf")
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),
                              i,len(writer.pages)))
    writer.add_metadata({"/Title":TITLE,"/Author":"研究补充稿","/Creator":"XeLaTeX and ReportLab"})
    writer.write(OUT)
    print(len(writer.pages), "pages", OUT)
