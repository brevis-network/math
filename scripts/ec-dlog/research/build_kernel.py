"""Build the separate Chinese note on cyclic quotients and nonreduced characters."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import ROOT, HERE, marks, note

WORK = ROOT/'tmp/pdfs/kernel'
OUT = ROOT/'output/pdf/elliptic-kernel-evaluation.pdf'
TITLE = '循环核多项式、商同源与子群判定'
PARTS = [('一','用普通网求核多项式的值','kernel-oracle.md',6),
         ('二','从核多项式到规范商映射','kernel-velu.md',5),
         ('三','特征整除阶时的求和与偶数阶的合成','kernel-general.md',5),
         ('四','特征幂阶的规范化因子','kernel-primary.md',5),
         ('五','乘积空间的平移投影与横向导数','orthogonal-trace.md',5),
         ('六','只知道消去数时的平移求和','glued-quotient.md',5),
         ('七','不分解消去数的真实阶检验','order-reflection.md',7),
         ('八','多个线性方程的共同可解性','joint-membership.md',6)]
SEC=re.compile(r'\\subsection\*\{([0-9]+)\. ([^\n}]+)\}')


def part(idx,num,title,fn,stop):
    text=note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
    text=text.replace(r'\mathbbm',r'\mathbb')
    def header(m):
        k, name=m.groups()
        return (r'\Needspace{5\baselineskip}\pdfbookmark[1]{'+k+'　'+name+'}{p'+str(idx)+'.'+k+
                r'}\section*{'+k+'. '+name+'}')
    text=SEC.sub(header,text)
    assert r'\subsection*' not in text
    return r"""
\clearpage
\pdfbookmark[0]{第%s部分　%s}{p%d}
\noindent{\small\sffamily\bfseries\color{pine}第%s部分}\par
\vspace{5pt}
\noindent{\Large\bfseries\sffamily\color{navy}%s}\par
\vspace{5pt}
\noindent{\color{rulecol}\rule{\linewidth}{0.6pt}}\par
\smallskip
""" % (num,title,idx,num,title)+text


def build():
    WORK.mkdir(exist_ok=True,parents=True)
    OUT.parent.mkdir(exist_ok=True,parents=True)
    base=(ROOT/'paper/main.tex').read_text().split(r'\input{intro}',1)[0]
    base=base.replace(r'\usepackage{unicode-math}',r'''\usepackage{calc,longtable}
\usepackage{array}
\usepackage{unicode-math}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}''')
    base=re.sub(r'\\hypersetup\{pdftitle=.*',lambda _:r'\hypersetup{pdftitle={'+TITLE+r'},pdfauthor={独立研究稿}}',base)
    base=base.replace('10.65pt}{16.1pt','10.45pt}{15.9pt')
    pieces=[base,(HERE/'kernel-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'kernel-closing.tex').read_text(),r'\end{document}'])
    (WORK/'kernel.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797285000',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','kernel.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2600:])
    doc=PdfReader(WORK/'kernel.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   CYCLIC QUOTIENTS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
