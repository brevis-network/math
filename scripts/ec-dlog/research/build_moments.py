"""Build the independent note on uncolored subsets and elliptic moments."""
import os
import re
import subprocess
from pypdf import PdfReader, PdfWriter
from build_supplement import HERE, ROOT, marks, note

WORK = ROOT / 'tmp/pdfs/moments'
OUT = ROOT / 'output/pdf/elliptic-subset-moments.pdf'
TITLE = '从一张点表到椭圆评价行列式的幂和'
PARTS = [('一', '用平移消去数位分组', 'uncolored.md', 6),
         ('二', '有限域差值幂乘积的求和', 'trace-difference.md', 6),
         ('三', '小特征的椭圆评价行列式幂和', 'elliptic-moments.md', 7),
         ('四', '用素数幂处理任意输入特征', 'integer-moments.md', 8)]
SEC = re.compile(r'\\subsection\*\{([0-9]+)\. ([^}]+)\}')
BUDGET = r"""
\subsection*{与时间目标的对应}
下表把同一选择下的量写在一起。若用二进制整数计算参数，
取 $e$ 与 $\log_2 e$ 的向上整数界即可，不影响渐近式。
\begin{center}
\begin{tabular}{@{}ll@{}}
\toprule
量 & 随域位长增长的上界\\
\midrule
选取个数 $d$ & $O((n/\log n)^{2/3})$\\
最长一位的位数 & $O(X)$\\
表长 $N$ & $2^{O(X)}$\\
$\sqrt{d}\log n$ & $O(X)$\\
调用次数 & $n^{O(1)}$\\
\bottomrule
\end{tabular}
\end{center}
\noindent 下一节把所需读数写成矩阵子式的幂和。这样能够分开检查
表的生成、子集求和、幂次和最终验证这四项成本。
"""
EXAMPLE = r"""
\Needspace{9\baselineskip}\subsection*{算例　一次平移消除三十个多余表示}
用阶为 \(32769\) 的抽象循环群检查算术。取 \(B_0=B_1=128\)，
\(A=16384\)，表中标量为 \(1,\ldots,127\) 和 \(128,256,\ldots,127\cdot128\)。
以 \(x=8192\) 为例。没有平移时，\(x=64\cdot128\)。
从第二组取两个不同的数，和为 \(x\) 的选择就有 31 个，
分别为 \(j\cdot128\) 与 \((64-j)\cdot128\)，其中 \(1\le j\le31\)。

取 \(l=2\)，则 \(C_l=8\)，\(S_l=8(1+128)=1032\)。
在 \(-4\le k\le8\) 时，
\[
  [x+S_l+kr]_{128^2}=72\cdot128+(8+k).
\]
两位总是至少为二。取 \(\tau=0\)，唯一能取的两个数是 \(8\) 与 \(72\cdot128\)。
减去平移量即回到 \(8192\)。算法遍历所有指定的 \(l\)，无需预知这个例子中的好平移。
"""
CLOSE = r"""
\clearpage
\pdfbookmark[0]{核验范围与复现}{evidence}
\noindent{\small\sffamily\bfseries\color{pine}附记\qquad 验证材料}\par
\vspace{5pt}
\noindent{\Large\bfseries\sffamily\color{navy}核验范围与复现}\par
\vspace{5pt}
\noindent{\color{rulecol}\rule{\linewidth}{0.6pt}}\par
\smallskip
各项检验都使用固定小例，直接计算的参照式与被检验的变换分开实现。
它们分别检查关键恒等式。幂和算法的完整递归、整数重构与最坏位时间仍需独立审读。

\section*{数位与有限域}
第一部分在十二张较小的表中共枚举 391,776 个子集。
11,160 次整表调用包含 51 次多解，刻意让多解时的回答不一致。
96 次完整读数均恢复了指定值，其中 12 次为首个正周期。
在另一批含负代表的混合进制参数中，共检查 113,376 个单独排除条件。

第二部分在特征二、三、五中把每一项直接化成有理函数，
除去公共因子后再与分组的局部展开比较。55 个归一化多项式全部由节点处的展开重建。
619 次节点检查中包含归一化前有负阶的局部项。

\section*{评价行列式与素数幂}
第三部分在五个小域上对照 900 个子式的秩与点和，
包括在二扭点处的截面评价。另用不同的点次序核对 85 次颜色展开，
检查 100 次第四部分式 (3) 的置换恒等式。
两次辅助表重构分别使用模 \(3^3\) 和 \(5^2\) 的二次扩环，共核对 60 个输入矩。

第四部分用多项式除法和局部坐标变换分别计算节点展开。
五个模型覆盖 \(3^2,3^3,3^4,5^2,5^3\)。
两例省去精度修正时会有非零余数。修正后，20 个节点展开均与商多项式一致，
其中 144 个局部坐标带有非零的幂零极项系数。

\section*{Lean 与脚本}
\texttt{Uncolored.lean} 以各位权及高低分解为输入，核验平移间隔、负数取余、
遗漏一位的进位上界、绕回数和五个高位的覆盖。
\texttt{TraceEnergy.lean} 核验平方和不等式、公共因子下界、剩余次数、
不均衡组的精度估计，以及幂零理想中常数项对多项式乘积低次系数的约束。
两份文件各有 13 项具名公理报告。未形式化椭圆曲线的几何、全部级数运算和位复杂度。

在带有原工程依赖的环境中，从项目根目录运行
\texttt{bash research/verify.sh}。以下脚本位于研究目录中。
\begin{center}
\begin{tabular}{@{}ll@{}}
\texttt{test\_uncolored.py}&\texttt{test\_trace\_difference.py}\\
\texttt{test\_elliptic\_moments.py}&\texttt{test\_prime\_power\_jets.py}
\end{tabular}
\end{center}
"""
def part(idx, num, title, fn, stop):
    text = note(fn).split(r'\subsection*{'+str(stop)+'.',1)[0]
    if idx == 1:
        text = text.replace('由评价空间的论证有',
            r'由属一曲线的\href{https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/94cf817bccece2b52ba143a8164a3a7c_MIT18_783S21_notes23.pdf\#page=7}{主除子判据}及 Riemann--Roch 定理有')
        text = text.replace(r'\subsection*{5.',BUDGET + r'\clearpage\subsection*{5.')
        text = text.replace('与逐位置的级数乘积相比，不再要求每个数位恰选一个。','查询时只规定所选表项的总数。')
        text = text.replace(r'\subsection*{3.', EXAMPLE+r'\subsection*{3.')
    if idx == 2:
        text = text.replace('二次相位子类之外的','')
        text = text.replace('第 6 节给出与椭圆网展开的关系和还需满足的条件。','第三部分将其用于评价行列式。')
        text = text.replace('各位置的并非固定的模二部分','各位置中未固定的模二部分')
    if idx == 3:
        text = text.replace('按评价矩阵的说明取值','乘以局部参数后求值')
        text = text.replace('原稿的初等对称函数','第二部分的初等对称函数')
        text = text.replace('总平方和截断原则','平方和的非负性')
        text = text.replace('迹分组第 2 节','第二部分第 2 节')
        text = text.replace('由对称单项式计数的式 (6)','由第二部分式 (6)')
        text = text.replace(r'若 \(p\) 大，迹分组中的 \(p\) 也会很大。','第四部分将消去对输入特征数值的依赖。')
    if idx == 4:
        text = text.replace('第 4 节的合并方法','第三部分第 4 节的合并方法')
        text = text.replace('颜色与符号公式','第三部分的颜色与符号公式')
        text = text.replace('幂和的交换规则第 3 节','第三部分第 3 节的交换规则')
        text = text.replace('差值幂原稿','第二部分').replace('有限域计数第 2 节','第二部分第 2 节')
        text = text.replace('带颜色的分拆计数式 (6)','第二部分式 (6)')
        text = text.replace('幂和定义','第三部分的幂和定义')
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
    pieces = [base,(HERE/'moments-opening.tex').read_text()]
    for i,item in enumerate(PARTS,1):
        pieces.append(part(i,*item))
    pieces.extend([CLOSE,r'\end{document}'])
    (WORK/'moments.tex').write_text('\n'.join(pieces))
    env = dict(os.environ,SOURCE_DATE_EPOCH='1797240600',FORCE_SOURCE_DATE='1')
    for _ in range(2):
        job = subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',
                              '-file-line-error','moments.tex'],cwd=WORK,env=env,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if job.returncode:
            raise SystemExit(job.stdout.decode(errors='replace')[-2600:])
    src = PdfReader(WORK/'moments.pdf')
    writer = PdfWriter(clone_from=src)
    for i,page in enumerate(writer.pages,1):
        page.merge_page(marks(float(page.mediabox.width),float(page.mediabox.height),
                              i,len(writer.pages),'ELLIPTIC CURVES   /   SUBSET MOMENTS',
                              'RESEARCH NOTE     14 DEC 2026'))
    writer.add_metadata({'/Title':TITLE,'/Author':'独立研究稿','/Creator':'XeLaTeX and ReportLab'})
    writer.write(OUT)
    print(len(writer.pages),'pages',OUT)


if __name__ == '__main__':
    build()
