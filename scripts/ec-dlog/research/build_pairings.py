"""Build the separate Chinese note on the multiplicative group and small embedding degrees."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import ROOT, HERE, marks, note

WORK = ROOT/'tmp/pdfs/pairings'
OUT = ROOT/'output/pdf/elliptic-pairings-and-short-characters.pdf'
TITLE = '按消去数求和与小嵌入度配对'
PARTS = [('一','按消去数计算乘法字符','short-characters.md',5),
         ('二','用乘法子群构造辅助域','split-fields.md',5),
         ('三','任意特征下的小嵌入度分量','large-pairings.md',10)]
SEC=re.compile(r'\\subsection\*\{([0-9]+)\. ([^\n}]+)\}')


def part(idx,num,title,fn,stop):
    text=note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
    for a,b in [('按消去数的算法','第一部分的算法'),('按消去数的字符和','第一部分的字符和'),
                ('按消去数的乘法字符和','第一部分的乘法字符和'),('分量上的标量壳','第一部分的标量壳'),
                ('按域构造稿','按第二部分'),('由扩域构造','由第二部分的扩域构造'),
                ('按乘法字符和','按第一部分的乘法字符和'),('字符和的域中步骤','第一部分中域上的步骤')]:
        text=text.replace(a,b)
    if idx==3:
        text=text.replace(r'\subsection*{8.',r'\clearpage\subsection*{8.')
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
    pieces=[base,(HERE/'pairings-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'pairings-closing.tex').read_text(),r'\end{document}'])
    (WORK/'pairings.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797285000',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','pairings.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2600:])
    doc=PdfReader(WORK/'pairings.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   PAIRINGS AND CHARACTER SUMS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
