"""Typeset the proof and its numerical checks as an independent note."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import HERE, ROOT, note, marks

WORK = ROOT / "tmp/pdfs/modular"
OUTPUT = ROOT / "output/pdf/binary-supersingular-generators.pdf"
TITLE = "二元域上超奇异椭圆曲线的确定性多项式时间生成集构造"
END = r"""
\medskip
\notehead{两份参考稿}
\begin{enumerate}[leftmargin=1.5em,itemsep=3pt]
\item \emph{Discrete logarithms in binary fields by interpolation and elliptic curves}.
2026 年 12 月 14 日研究稿，定理 1.1。
第 8 节使用其确定性多项式时间乘法群定理。
\item 《特征二有限域上椭圆曲线离散对数的确定性算法》。
2026 年 12 月 13 日研究稿及所附超奇异曲线说明。
第 7 节给出所用的坐标变换与 Frobenius 计算。
\end{enumerate}
\end{document}
"""


def table(match):
    block = match.group(0)
    rows = block.split(r"\endlastfoot",1)[1].split(r"\end{longtable}")[0]
    if "位置" in block:
        cols = "lccc"
        title = r"位置 & $(\ord r,\ord w,\ord c,\ord b)$ & $a_i$ 的乘子 & 新判别式的阶"
    else:
        cols = "rrrrrrr"
        title = r"$s$ & $\ell$ & $m$ & 商像 & 轨道长为 $m$ & 群指数 $A$ & 配对阶最小公倍数"
    return r"""\begin{center}
\setlength{\tabcolsep}{6pt}\renewcommand{\arraystretch}{1.3}
\begin{tabular}{@{}%s@{}}
\toprule
%s\\
\midrule
%s
\bottomrule
\end{tabular}
\end{center}""" % (cols, title, rows)


def build():
    WORK.mkdir(parents=True, exist_ok=True)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    prefix = (ROOT / "paper/main.tex").read_text().split(r"\input{intro}",1)[0]
    prefix = prefix.replace(r"\usepackage{unicode-math}",
                            r"\usepackage{tikz,calc}"+"\n"+r"\usepackage{unicode-math}")
    prefix = re.sub(r"\\hypersetup\{pdftitle=.*",lambda _:r"\hypersetup{pdftitle={"+TITLE+r"},pdfauthor={独立研究稿}}",prefix)
    body = note("modular-generators.md").replace(r"\subsection*", r"\section*")
    body = body[body.index(r"\section*{1."):]
    body = re.sub(r"\\begin\{longtable\}.*?\\end\{longtable\}",table,body,flags=re.S)
    body = re.sub(r"\\section\*\{([0-9]+)\. ([^}]+)\}",
                  r"\\Needspace{6\\baselineskip}\\pdfbookmark[0]{\1　\2}{s\1}\\section*{\1. \2}", body)
    body = body.replace(r"\pdfbookmark[0]{9　", r"\clearpage\pdfbookmark[0]{9　")
    src = prefix + (HERE / "modular-opening.tex").read_text() + "\n\\clearpage\n" + body + END
    (WORK/"modular.tex").write_text(src)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797206400", FORCE_SOURCE_DATE="1")
    for _ in range(2):
        job = subprocess.run(["xelatex","-no-shell-escape","-interaction=nonstopmode",
                              "-halt-on-error","-file-line-error","modular.tex"],
                             cwd=WORK,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if job.returncode:
            raise SystemExit(job.stdout.decode(errors="replace")[-2550:])
    pdf = PdfReader(WORK/"modular.pdf")
    writer = PdfWriter(clone_from=pdf)
    for i, page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),
                              i,len(writer.pages),"ELLIPTIC CURVES   /   CHARACTERISTIC 2",
                              "RESEARCH NOTE     14 DEC 2026"))
    writer.add_metadata({"/Title":TITLE, "/Author":"独立研究稿", "/Creator":"XeLaTeX and ReportLab"})
    writer.write(OUTPUT)
    print(len(pdf.pages),"pages",OUTPUT)


if __name__ == "__main__":
    build()
