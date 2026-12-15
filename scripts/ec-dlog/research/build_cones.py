"""Build the separate Chinese note on the two reflections and common shell weights."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import ROOT, HERE, marks, note

WORK = ROOT/'tmp/pdfs/cones'
OUT = ROOT/'output/pdf/elliptic-cones-and-shells.pdf'
TITLE = '倍乘商的短表示与公共壳权的长度'
PARTS = [('一','两条边界可以分别移动','centered-cone.md',5),
         ('二','在一个反射轨道中能缩短多少','reflection-orbits.md',5),
         ('三','三角数阶的连续段与约数修正','triangular-slices.md',6),
         ('四','共用总次数的短表示与符号限制','common-energy.md',6),
         ('五','由低维的阶排除高维的截断长度','shell-orders.md',4),
         ('六','高斯整数壳权的射影曲线','shell-geometry.md',7),
         ('七','从尖点的局部阶到乘积空间维数','shell-rank.md',7),
         ('八','嵌套模数的最短连续前缀','shell-divisors.md',4)]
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
    pieces=[base,(HERE/'cones-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'cones-closing.tex').read_text(),r'\end{document}'])
    (WORK/'cones.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797285000',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','cones.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2600:])
    doc=PdfReader(WORK/'cones.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   CONES AND SHELL WEIGHTS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
