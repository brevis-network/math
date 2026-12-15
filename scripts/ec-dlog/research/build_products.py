"""Build the note on deterministic splitting and short intervals."""
import re
from build_constants import (ROOT, HERE, PdfReader, PdfWriter, os, subprocess,
                             marks, note, SEC)
WORK = ROOT/'tmp/pdfs/products'
OUT = ROOT/'output/pdf/elliptic-orders-and-short-intervals.pdf'
TITLE = '群阶分拆与短区间内的曲线数'
PARTS = [('一','辅助素数上的光滑偶数','auxiliary-orders'),
         ('二','由群阶的低位逐对分开素因子','pair-sampling'),
         ('三','在每个域上计数的短区间估计','hasse-products'),
         ('四','允许少量例外域时缩短整数块','dense-blocks'),
         ('五','在固定无零带条件下的多项式时间子族','polynomial-blocks'),
         ('六','用三重指数和把剩余块缩到接近四分之一','three-quarter'),
         ('七','把曲线的 j 不变量也用于群阶分拆','invariant-sampling'),
         ('八','用大值集合缩小辅助偶数的光滑性上限','four-sevenths'),
         ('九','将四分之七估计分别用于群阶和辅助曲线','nested-blocks')]


def part(num,title,source):
    t=note(source+'.md').split(r'\subsection*{8. 有限核对}',1)[0]
    if source=='four-sevenths':
        t=t.split(r'\subsection*{6. 有限核对}',1)[0]
    for a,b in [('本篇','本部分'),('本页','本部分'),('辅助偶数第','第一部分第'),
                ('辅助计数第','第一部分第'),('辅助偶数式','第一部分式'),
                ('群阶分拆第','第二部分第'),('群阶试验第','第二部分第'),
                ('逐对分拆第','第二部分第'),('短区间估计第','前稿短区间估计第')]:
        t=t.replace(a,b)
    if source=='three-quarter':
        t=t.replace(r'\real{0.16}',r'\real{0.14}').replace(r'\real{0.59}',r'\real{0.16}').replace(r'\real{0.25}',r'\real{0.70}')
    code='p'+str([x[0] for x in PARTS].index(num)+1)
    def heading(m):
        k,name=m.groups()
        return (r'\Needspace{5\baselineskip}\pdfbookmark[1]{'+k+'　'+name+'}{'+code+'.'+k+
                r'}\section*{'+k+'. '+name+'}')
    t=SEC.sub(heading,t)
    if source=='four-sevenths':
        for index in ('4','5'):
            key=r'\Needspace{5\baselineskip}\pdfbookmark[1]{'+index+'　'
            t=t.replace(key,r'\clearpage '+key)
    if source=='auxiliary-orders':
        t=t.replace(r'由 \(t=0\) 归一化',r'\clearpage 由 \(t=0\) 归一化')
    if source in ('hasse-products','three-quarter','four-sevenths','nested-blocks'):
        t=r'\begingroup\fontsize{10.25pt}{15.1pt}\selectfont' + '\n'+t+r'\par\clearpage\endgroup'
    assert r'\subsection*' not in t, source
    return r'''
\clearpage
\pdfbookmark[0]{第%s部分　%s}{%s}
\noindent{\small\sffamily\bfseries\color{pine}第%s部分}\par
\vspace{5pt}
\noindent{\Large\bfseries\sffamily\color{navy}%s}\par
\vspace{5pt}
\noindent{\color{rulecol}\rule{\linewidth}{0.6pt}}\par
\smallskip
'''%(num,title,code,num,title)+t


def build():
    WORK.mkdir(exist_ok=True,parents=True)
    OUT.parent.mkdir(exist_ok=True,parents=True)
    base=(ROOT/'paper/main.tex').read_text().split(r'\input{intro}',1)[0]
    base=base.replace(r'\usepackage{unicode-math}',r'''\usepackage{calc}
\usepackage{unicode-math}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}''')
    base=re.sub(r'\\hypersetup\{pdftitle=.*',lambda _:r'\hypersetup{pdftitle={'+TITLE+r'},pdfauthor={独立研究稿}}',base)
    base=base.replace('10.65pt}{16.1pt','10.5pt}{16.1pt')
    pieces=[base,(HERE/'products-opening.tex').read_text()]
    for item in PARTS:
        pieces.append(part(*item))
    pieces.extend([(HERE/'products-closing.tex').read_text(),r'\end{document}'])
    (WORK/'products.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797273600',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','products.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2100:])
    doc=PdfReader(WORK/'products.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   ORDERS AND SHORT INTERVALS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
