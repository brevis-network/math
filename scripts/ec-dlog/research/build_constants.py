"""Build the separate Chinese note on the constant and two Frobenius reductions."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import ROOT, HERE, marks, note

WORK = ROOT/'tmp/pdfs/constants'
OUT = ROOT/'output/pdf/elliptic-constants-and-frobenius.pdf'
TITLE = '椭圆曲线离散对数的时间主常数'
PARTS = [('一','用 Frobenius 作标量进制','frobenius-digits.md',7),
         ('二','用短整数关系恢复整个子群','relation-oracle.md',6),
         ('三','Legendre 截面与例外同构类','ulmer-specialization.md',6),
         ('四','多个 Fermat 曲线端点共用一次开根','hermitian-lifting.md',4),
         ('五','小特征下除少量同构类外的时间常数','ulmer-oracle.md',8),
         ('六','换格、混合数位和模群指数的代价','primitive-shells.md',6),
         ('七','两个短整数和一条斜带能否直接表示长半轴','affine-strips.md',6)]
SEC=re.compile(r'\\subsection\*\{([0-9]+)\. ([^\n}]+)\}')


def part(idx,num,title,fn,stop):
    text=note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
    text=re.sub(r'\[按 \\\(b\+1\\\) 分解\]\([^)]+\)',lambda _:r'按 \(b+1\) 分解',text)
    for a,b in [('第 1 篇','第三部分'),('原稿的小空间重算','原稿附录 F 的小空间重算'),
                ('本页','本部分'),('本篇','本部分'),
                ('Frobenius 进制第','第一部分第'),('共同开根第','第四部分第'),
                ('截面计数第','第三部分第')]:
        text=text.replace(a,b)
    if idx in (2,3):
        caption=r'\subsection*{4.'
        extra=(HERE/'constants-example.tex').read_text() if idx==3 else ''
        text=text.replace(caption,extra+r'\clearpage'+caption)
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
    pieces=[base,(HERE/'constants-opening.tex').read_text(),(HERE/'constants-bounds.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'constants-closing.tex').read_text(),r'\end{document}'])
    (WORK/'constants.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797261600',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','constants.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2600:])
    doc=PdfReader(WORK/'constants.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   FROBENIUS AND SHORT RELATIONS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
