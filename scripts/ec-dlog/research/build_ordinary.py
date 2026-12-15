"""Build the independent note on ordinary curves and pairing points."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import HERE, ROOT, marks, note

WORK = ROOT / 'tmp/pdfs/ordinary'
OUT = ROOT / 'output/pdf/ordinary-pairings-and-generators.pdf'
TITLE = '普通椭圆曲线的配对点与生成表'
PARTS = [('一','基点的自配对','self-tate.md',7),
         ('二','输入点的横坐标与平移覆盖','translated-points.md',7),
         ('三','二元曲线的两极点覆盖','ordinary-orbits.md',7),
         ('四','联合轨道维数限制下的完整搜索','orbit-search.md',6)]
SEC = re.compile(r'\\subsection\*\{([0-9]+)\. ([^}]+)\}')

def part(idx,num,title,fn,stop):
    text=note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
    text=text.replace('自配对稿第','第一部分第').replace('平移表稿第','第二部分第')
    text=text.replace('删点生成引理第 6 节','附录的删点生成引理')
    text=text.replace('生成表定理第','第三部分第').replace('两极点生成表的直接构造','第三部分的直接构造')
    text=text.replace('完整搜索，按原域','第四部分的完整搜索，按原域')
    text=text.replace('用户的二元乘法群稿','二元乘法群稿')
    text=text.replace('按该文式','按第四部分式').replace('同一节证明','第一部分第 5 节证明')
    text=text.replace('配对约定与实际求值第 1 节','第一部分第 1 节')
    text=text.replace('配对完美性和求值第 1 节','第一部分第 1 节')
    if idx==2:
        text=text.replace(r'\textbf{一维。}',r'\clearpage\textbf{一维。}')
    if idx==3:
        text=text.replace('按短消去数第 1 节更新基点与目标',
            r'若该块基点阶为 \(r\)，读出 \(x\)，则把基点乘以 \(r\)，目标减去旧基点的 \(x\) 倍，再解余下的块')
        text+='\n'+(HERE/'ordinary-examples.tex').read_text()
    if idx==4:
        text=text.replace(r'\subsection*{5.',r'\clearpage\subsection*{5.')
        text+='\n'+(HERE/'ordinary-case.tex').read_text()
    def header(m):
        n, name = m.groups()
        return (r'\Needspace{6\baselineskip}\pdfbookmark[1]{'+n+'　'+name+'}{s'+
                str(idx)+'.'+n+r'}\section*{'+n+'. '+name+'}')
    text = SEC.sub(header, text)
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
    WORK.mkdir(exist_ok=True, parents=True)
    OUT.parent.mkdir(exist_ok=True, parents=True)
    base = (ROOT/'paper/main.tex').read_text().split(r'\input{intro}',1)[0]
    base = base.replace(r'\usepackage{unicode-math}',r'''\usepackage{tikz,calc}
\usepackage{unicode-math}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}''')
    base = re.sub(r'\\hypersetup\{pdftitle=.*',lambda _:r'\hypersetup{pdftitle={'+TITLE+r'},pdfauthor={独立研究稿}}',base)
    base = base.replace('10.65pt}{16.1pt','10.4pt}{15.8pt')
    pieces = [base,(HERE/'ordinary-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([(HERE/'ordinary-closing.tex').read_text(),r'\end{document}'])
    (WORK/'ordinary.tex').write_text('\n'.join(pieces))
    env = dict(os.environ,SOURCE_DATE_EPOCH='1797248700',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        job = subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                              '-file-line-error','ordinary.tex'],cwd=WORK,env=env,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if job.returncode:
            raise SystemExit(job.stdout.decode(errors='replace')[-2600:])
    src = PdfReader(WORK/'ordinary.pdf')
    writer = PdfWriter(clone_from=src)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),
                              i,len(writer.pages),'ELLIPTIC CURVES   /   ORDINARY MODELS',
                              'RESEARCH NOTE     14 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__ == '__main__':
    build()
