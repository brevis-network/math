"""Build the Frobenius-graph note including the generation lemmas."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import HERE, ROOT, marks, note

WORK = ROOT / "tmp/pdfs/graphs"
OUT = ROOT / "output/pdf/frobenius-graphs-and-supersingular.pdf"
TITLE = "两张 Frobenius 图上的插值与小特征超奇异曲线的离散对数"
FRONT_END = r"""
\subsection*{证明的两个问题}
\noindent
第一，有限个样本为何足以恢复指数的每一位？
把一个关系限制到两张相交的图上，延拓后就能从局部零阶控制各位误差。
第二，线性系统的不同解为何给出同一组比例？
加权交数在交换两个参数后不变，模平方比较把投影限制在同一条直线上。
\begin{center}
\begin{tikzpicture}[x=1cm,y=1cm,>=stealth,
    every node/.style={font=\small,text=navy,align=center,inner sep=2pt}]
\node (m) at (2.2,0.85) {\sffamily 关系表\\第 4 至 8 节};
\node (g) at (2.2,-0.65) {\sffamily 指数恢复\\第 1 至 3 节};
\node (t) at (7.2,0.1) {\sffamily 乘法群对数\\第 9 节};
\node (u) at (7.2,-1.4) {\sffamily 扩域生成集\\附录 A};
\node (e) at (12.5,-0.65) {\sffamily 椭圆曲线对数\\第 10 节};
\draw[->,pine] (m.east) -- (t.west);
\draw[->,pine] (g.east) -- (t.west);
\draw[->,pine] (t.east) -- (e.west);
\draw[->,pine] (u.east) -- (e.west);
\end{tikzpicture}
\end{center}
\smallskip
\noindent{\small\color{slate}本稿由 OpenAI Codex 辅助撰写。第 11 节记录小域恒等式核对，未完成整条证明的形式化。附录 A 使用独立的节号和公式编号。}
\clearpage
"""
APPENDIX = r"""
\clearpage
\pdfbookmark[0]{附录 A　扩域生成集}{appA}
\noindent{\small\bfseries\sffamily\color{pine}附录 A\quad / \quad 第 10 节的几何输入}\par
\vspace{6pt}
\noindent{\Large\bfseries\sffamily\color{navy}从模参数化到椭圆曲线的扩域生成集}\par
\vspace{5pt}
\noindent{\color{rulecol}\rule{\linewidth}{0.6pt}}\par
\medskip
\noindent 下文给出第 10 节使用的生成性论证，包含所需的删点引理。
本附录中的节号及公式号独立于正文。所有构造都在显式有限域中进行。
"""
SEC = re.compile(r"\\subsection\*\{([0-9]+)\. ([^}]+)\}")


def sections(text, app=False):
    def header(m):
        n, title = m.groups()
        name = ("A." if app else "") + n
        mode = "1" if app else "0"
        return (r"\Needspace{6\baselineskip}\pdfbookmark[" + mode + "]{" +
                name + "　" + title + "}{sec" + name + r"}\section*{" +
                name + ". " + title + "}")
    return SEC.sub(header, text)


def manuscript():
    base = (ROOT / "paper/main.tex").read_text().split(r"\input{intro}",1)[0]
    base = base.replace(r"\usepackage{unicode-math}",
                        r"""\usepackage{tikz,calc}
\usepackage{unicode-math}
\providecommand{\square}{\mdlgwhtsquare}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}""")
    base = re.sub(r"\\hypersetup\{pdftitle=.*",
                  lambda _:r"\hypersetup{pdftitle={"+TITLE+r"},pdfauthor={独立研究稿}}",base)
    base = base.replace("10.65pt}{16.1pt","10.4pt}{15.8pt")
    body = note("frobenius-graphs.md")
    intro, body = body.split(r"\subsection*{1.",1)
    intro = intro.replace("用户提供的二元域研究稿", "二元域参考稿")
    intro = intro.replace("扩域生成集证明第 1 至 6 节", "附录 A 的生成集定理")
    body = body.replace("扩域生成集证明第 6 节","附录 A.6").replace("扩域生成集证明定理 1","附录 A 定理 1")
    body = body.replace("详见记录。","").replace("检验记录包含", "两个样例取")
    body = sections(r"\subsection*{1."+body)
    app = note("transfer.md")
    thm = app[:app.index("表中可以有冗余项")]
    gen = app[app.index(r"\subsection*{1."):app.index(r"\subsection*{7.")]
    gen = gen.replace("，一般\\(a\\) 将用于第 7 节", "")
    gen = gen.replace("，一般 \\(a\\) 将用于第 7 节", "")
    gen = gen.replace("与完整级下降第 4 节相同，取算术 Frobenius 作用", "取算术 Frobenius 作用")
    gen = gen.replace("由删点生成引理第 6 节", "由附录末的删点生成引理")
    gen = gen.replace(r" b_2=a_1^2+4a_2,\qquad",r" \begin{gathered}b_2=a_1^2+4a_2,\qquad")
    gen = gen.replace(r" b_6=a_3^2+4a_6,\qquad",r" b_6=a_3^2+4a_6,\\")
    gen = gen.replace(r"36b_2b_4-216b_6 .",r"36b_2b_4-216b_6 .\end{gathered}")
    gen = gen.replace("https://archive.numdam.org/item/10.24033/asens.1183.pdf",
                      "https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf")
    gen = sections(gen,True)
    aux = note("modular-generators.md")
    lemma = aux[aux.index(r"\textbf{删点生成引理。}"):aux.index("在本构造中，")]
    heading = r"\Needspace{7\baselineskip}\pdfbookmark[1]{A.7　删点生成引理}{deleted}\section*{A.7. 删去有限个有理点后的生成性}"
    return "\n".join([base,(HERE/"graphs-opening.tex").read_text(),intro,FRONT_END,body,
                      APPENDIX,thm,gen,heading,lemma,r"\end{document}"])


def build():
    WORK.mkdir(parents=True,exist_ok=True)
    OUT.parent.mkdir(parents=True,exist_ok=True)
    (WORK/"graphs.tex").write_text(manuscript())
    env = dict(os.environ,SOURCE_DATE_EPOCH="1797228000",FORCE_SOURCE_DATE="1")
    for _ in range(2):
        job = subprocess.run(["xelatex","-no-shell-escape","-interaction=nonstopmode",
                              "-halt-on-error","-file-line-error","graphs.tex"],
                             cwd=WORK,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if job.returncode:
            raise SystemExit(job.stdout.decode(errors="replace")[-2550:])
    pdf = PdfReader(WORK/"graphs.pdf")
    writer = PdfWriter(clone_from=pdf)
    for i, page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),
                              i,len(writer.pages),"FINITE FIELDS   /   FROBENIUS GRAPHS",
                              "RESEARCH NOTE     14 DEC 2026"))
    writer.add_metadata({"/Title":TITLE, "/Author":"独立研究稿", "/Creator":"XeLaTeX and ReportLab"})
    writer.write(OUT)
    print(len(pdf.pages),"pages",OUT)


if __name__=="__main__":
    build()
