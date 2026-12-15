"""Build the separate Chinese note on the periodic probes and cubic sums."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import ROOT, HERE, marks, note

WORK = ROOT/'tmp/pdfs/probes'
OUT = ROOT/'output/pdf/elliptic-periodic-probes.pdf'
TITLE = '周期和、未知点阶与平移投影'
PARTS = [('一','从交错幂矩找出真因子','divisor-probes.md',4),
         ('二','用两个周期和处理未知点阶','periodic-probes.md',6),
         ('三','把剩余求和归到卷积三次项','cubic-convolution.md',7),
         ('四','利用最小异常约数省去一组窗口','isolated-probes.md',5),
         ('五','平方和与平移投影','theta-projection.md',5),
         ('六','用普通椭圆网选出非零投影','theta-jets.md',5),
         ('七','投影的除法与短步长的限制','theta-difference.md',4)]
SEC=re.compile(r'\\subsection\*\{([0-9]+)\. ([^\n}]+)\}')


def part(idx,num,title,fn,stop):
    text=note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
    text=text.replace('约数恢复引理的式 (2)','第一部分的式 (2)')
    text=text.replace('周期和的式 (5) 和 (9)','第二部分的式 (5) 和 (9)')
    text=text.replace('式 (2) 的交错幂矩标记','第一部分式 (2) 的交错幂矩标记')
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
    pieces=[base,(HERE/'probes-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'probes-closing.tex').read_text(),r'\end{document}'])
    (WORK/'probes.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797285000',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','probes.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2600:])
    doc=PdfReader(WORK/'probes.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   PERIODIC SUMS AND PROJECTIONS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
