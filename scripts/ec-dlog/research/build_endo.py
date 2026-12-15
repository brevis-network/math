"""Build the separate Chinese note on short endomorphism relations."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import ROOT, HERE, marks, note

WORK = ROOT/'tmp/pdfs/endo'
OUT = ROOT/'output/pdf/elliptic-short-endomorphisms.pdf'
TITLE = '短自同态与椭圆曲线的消去关系'
PARTS = [('一','把加权齐次式展开成短乘积','short-sections.md',4),
         ('二','用低次数自同态改写消去关系','short-endomorphism.md',5),
         ('三','小判别式普通曲线上的半长关系','cm-orders.md',6),
         ('四','沿同源图消去导子的小素数部分','cm-ascent.md',4),
         ('五','把圆分因子保留为自同态','cm-cyclotomic.md',6),
         ('六','在原点重构低次数自同态','cm-formal.md',6),
         ('七','直接用 Frobenius 的差构造上升核','cm-image.md',6),
         ('八','用二次序的理想缩短已知整数块','cm-blocks.md',5)]
SEC=re.compile(r'\\subsection\*\{([0-9]+)\. ([^\n}]+)\}')


def part(idx,num,title,fn,stop):
    text=note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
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
    base=base.replace(r'\usepackage{unicode-math}',r'''\usepackage{calc}
\usepackage{unicode-math}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}''')
    base=re.sub(r'\\hypersetup\{pdftitle=.*',lambda _:r'\hypersetup{pdftitle={'+TITLE+r'},pdfauthor={独立研究稿}}',base)
    base=base.replace('10.65pt}{16.1pt','10.45pt}{15.9pt')
    pieces=[base,(HERE/'endo-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'endo-closing.tex').read_text(),r'\end{document}'])
    (WORK/'endo.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797285000',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','endo.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2600:])
    doc=PdfReader(WORK/'endo.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   SHORT ENDOMORPHISMS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
