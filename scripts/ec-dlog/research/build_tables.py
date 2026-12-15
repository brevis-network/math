"""Build the companion note about tables, exceptional classes and subfields."""
import re
from build_constants import (ROOT, HERE, PdfReader, PdfWriter, os, subprocess,
                             marks, note, SEC)
WORK = ROOT/'tmp/pdfs/tables'
OUT = ROOT/'output/pdf/elliptic-tables-and-subfields.pdf'
TITLE = '从有限域点表到短整数关系'
PARTS = [('一','含线性项的射影根表','projective-orbits'),
         ('二','互为倒数的两张共轭表','reciprocal-orbits'),
         ('三','三根的仿射方程与覆盖计数','affine-cubic'),
         ('四','三循环的二次插值与单分支覆盖','quadratic-cubic'),
         ('五','从字符和较小的表逐列选点','ball-selection'),
         ('六','在指定曲线上解交比方程','cross-ratio-table'),
         ('七','有非零有理二扭点时的逐条保证','subfield-expansion'),
         ('八','保留一条直线的超平面束','pencil-search'),
         ('九','用矩阵迹处理最后一种根排列','trace-pencil'),
         ('十','共用平方根的两张点表','overlap-fibres'),
         ('十一','随机位、确定性验收和公共辅助串','overlap-seeds'),
         ('十二','用小维数的线性空间确定结点','fibre-centre'),
         ('十三','让大多数参数对都能任选一张合格表','dense-fibres')]


def part(num,title,source):
    t=note(source+'.md')
    if source.startswith('overlap-'):
        t=t.split(r'\subsection*{6.',1)[0]
        t=t.replace('在 (1) 所用小特征范围内','在第十部分 (1) 的小特征范围内')
        t=t.replace('覆盖 (1) 所用小特征范围内','覆盖第十部分 (1) 的小特征范围内')
        t=t.replace('故式 (15) 中','故第十部分式 (15) 中')
    if source in ('dense-fibres','fibre-centre'):
        stop=5 if source=='dense-fibres' else 4
        t=t.split(r'\subsection*{'+str(stop)+'.',1)[0]
        t=t.replace('沿用判别式 (6)、(7)','沿用第十部分判别式 (6)、(7)').replace('直接以 (6)、(7)','直接以第十部分 (6)、(7)')
        t=t.replace('验证 (8) 的点方程','验证第十部分 (8) 的点方程').replace('该文式 (9)、(10)','第十部分式 (9)、(10)')
        t=t.replace('式 (12) 右侧可以改为','第十部分式 (12) 右侧可以改为')
    for tail in (r'\textbf{有限检验。}',r'\textbf{有限核验。}',r'\subsection*{7. 可以复核的部分}'):
        t=t.split(tail,1)[0]
    for a,b in [('本篇','本部分'),('本页','本部分'),
                ('射影轨道第','第一部分第'),('二次插值第','第四部分第'),
                ('原计数第','前稿第五部分第'),('仿射方程的二阶矩','第三部分的二阶矩'),
                ('交比方程第','第六部分第'),('子域字符和第','第七部分第')]:
        t=t.replace(a,b)
    examples=re.split(r'(?m)^% ([a-z-]+)\n',(HERE/'tables-examples.tex').read_text())
    if source in examples[1::2]:
        t+='\n'+examples[examples.index(source)+1]
    if source=='affine-cubic':
        i=t.rfind(r'\begin{itemize}')
        assert i>0
        t=t[:i]+r'\clearpage'+t[i:]
    code='p'+str([x[0] for x in PARTS].index(num)+1)
    def heading(m):
        k,name=m.groups()
        return (r'\Needspace{5\baselineskip}\pdfbookmark[1]{'+k+'　'+name+'}{'+code+'.'+k+
                r'}\section*{'+k+'. '+name+'}')
    t=SEC.sub(heading,t)
    t=t.replace(r'\subsubsection*',r'\subsection*')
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
    base=base.replace('10.65pt}{16.1pt','10.45pt}{15.9pt')
    pieces=[base,(HERE/'tables-opening.tex').read_text()]
    for item in PARTS:
        pieces.append(part(*item))
    pieces.extend([(HERE/'tables-closing.tex').read_text(),r'\end{document}'])
    (WORK/'tables.tex').write_text('\n'.join(pieces))
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797268200',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                            '-file-line-error','tables.tex'],cwd=WORK,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors='replace')[-2100:])
    doc=PdfReader(WORK/'tables.pdf')
    writer=PdfWriter(clone_from=doc)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),i,len(writer.pages),
                              'ELLIPTIC CURVES   /   POINT TABLES AND SUBFIELDS',
                              'RESEARCH NOTE     15 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__=='__main__':
    build()
