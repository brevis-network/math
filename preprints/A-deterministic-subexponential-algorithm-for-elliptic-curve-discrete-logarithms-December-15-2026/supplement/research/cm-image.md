# 直接用 Frobenius 的差构造上升核

设 $E/\mathbb F_q$ 普通，$p\ge5$，记 $\mathcal O_K$ 为 $K=\mathbb Q(\pi)$ 的最大序，$\mathcal O_E=\operatorname{End}E$。令
$$
 \mathcal O_E=\mathbb Z+f_E\mathcal O_K,\quad
 \mathbb Z[\pi]=\mathbb Z+f_\pi\mathcal O_K,\quad
              4q-t^2=D_K f_\pi^2 .
$$
仍用 $D_K$ 表示基本判别式绝对值。令 $s=\lceil\sqrt n\rceil$，$X=\sqrt{n\log_2 n}$，$n=3+\lceil\log_2 q\rceil$。以下给出[逐级导子上升](cm-ascent.md)的另一种实现，适合 $f_\pi$ 中单个素数的**整份幂**可以列举的情况。对一般上升问题的背景可参看 [Galbraith、Gilchrist 与 Robert](https://opencryptology.org/2025/1243.pdf#page=4)。这里的位时间对所用扭点阶按数值的固定次多项式计费。

**候选命题。** 若 $D_K\le B=2^{Cs}$，且 $f_E$ 每个素因子 $\ell$ 均满足 $\ell^{v_\ell(f_\pi)}\le B$，则在 $2^{O(s)}$ 位时间及工作位内即可到达最大序模型，并在该模型上取得显式小次数自同态。相应的主常数由[已知分块的理想指标](cm-blocks.md)或[圆分因子](cm-cyclotomic.md)直接给出，无需再与 $2X_p/X$ 取最大。这里 $X_p$ 是把 $q$ 换成 $p$ 所得的主尺度。与逐级上升相比，这一结论加了对整份素数幂的限制。

## 1. 一个含多层信息的核

若 $m\mid f_\pi$ 且 $\gcd(m,f_\pi/m)=1$，写
$$
      \omega=\frac{e+\sqrt{-D_K}}2,\qquad
      e=D_K\bmod2,\qquad
      a=\frac{t-e f_\pi}2,\qquad \Gamma=\pi-[a].
$$
选定平方根方向，$\Gamma=f_\pi\omega$。另一方向只将 $\omega$ 换为共轭，同样是整基的一部分。$p\nmid m$。定义
$$
              H=\Gamma(E[m]),\quad \phi:E\longrightarrow E'=E/H .     \tag{1}
$$
这个像群在 Frobenius 下稳定。$\phi$ 可定义在原域上。设 $\pi'$ 为 $E'$ 的 Frobenius，则
$$
             \pi'-[a]\in m\operatorname{End}(E'),\qquad
             f_{E'}=f_E/\gcd(m,f_E).                              \tag{2}
$$

**证明。** $\Gamma/m\in\mathcal O_K$，可令其整迹与范数为 $T,L$。于是
$$
                 \Gamma^2=[mT]\Gamma-[m^2 L] .
$$
对 $P'\in E'[m]$，在几何点上取 $\phi(P)=P'$。$[m]P\in H$，故有 $S\in E[m]$ 满足 $[m]P=\Gamma S$。再取 $[m]U=S$，则 $P-\Gamma U\in E[m]$，且
$$
      \Gamma P=\Gamma(P-\Gamma U)+[T]\Gamma S-[mL]S\in H .
$$
因此 $(\pi'-[a])P'=O$。按可分商同源的泛性质得到 (2) 的第一式。这说明在 $\mathcal O_{E'}$ 的整基下，$\pi'$ 的第二个系数被 $m$ 整除，即 $m\mid f_\pi/f_{E'}$。每个 $\ell\mid m$ 已在 $m$ 中取足重数，故 $\ell\nmid f_{E'}$。在其他素数处，同源度仅含 $m$ 的素因子，导子赋值不变，从而得到第二式。

为看清核的大小，取 $\ell^F\Vert m$，$h=v_\ell(f_\pi/f_E)$。当 $h=F$ 时 $\Gamma$ 在 $E[\ell^F]$ 上为零。当 $h<F$ 时，$\Gamma$ 在 Tate 模上的矩阵所有元素的最小赋值为 $h$。事实上 $\Gamma/\ell^h\in\mathcal O_E$，而再除一次不在 $\mathcal O_E$，由[高度判据](cm-ascent.md#1-一个不需要实际计算大扭点的高度)即得。又其行列式为 $m^2 L$，被 $\ell^{2F}$ 整除。Smith 形第二个对角元的赋值至少为 $2F-h$。所以 (1) 在 $\ell$ 处的像为循环群，阶 $\ell^{F-h}$。合并得 $|H|=\gcd(m,f_E)$。计算过程不必先知道 $f_E$。

## 2. 全部计算留在原域

取短模型 $y^2=f(x)=x^3+A x+B_1$。先将 $a$ 模 $m$ 约化至 $[0,m)$，只在 $E[m]$ 上使用这个短代表。对非零且非二扭的横坐标，以 $m$ 除法多项式去掉二扭部分后的无重多项式 $M(x)$ 表示。它的次数至多 $m^2$。在 $\mathbb F_q[x]/M(x)$ 上计算 $x^q$ 及 $b=f(x)^{(q-1)/2}$，则 $\pi(x,y)=(x^q,b y)$。

若 $[a](x,y)=(R(x),S(x)y)$，则在 $x^q\ne R$ 的部分使用
$$
    x(\Gamma P)= f(x)\left(\frac{b+S(x)}{x^q-R(x)}\right)^2-x^q-R(x).
$$
$[a]P=O$ 的部分直接取 $x^q$，包括 $a=0$。若两横坐标相同，要区分两点相等和互负。前者将像原点略去，后者取 $[2]\pi P$ 的横坐标。所有分支只按相应分子、分母与当前多项式的最大公因子分开，在可逆的那一块上才作除法。倍点的有理式可以用除法多项式或射影倍加，允许 $p\mid a$。当 $m$ 偶时，二扭点另在 $f(x)$ 上处理。$a$ 偶则像的横坐标为 $x^q$。$a$ 奇时若 $x^q=x$ 则略去，否则取第三个根 $-x-x^q$。

对每块上得到的横坐标元素作乘法矩阵，求最小多项式，对全部块取首一最小公倍式 $H_0(X)$。每个商代数在代数闭包上是有限直积，其乘法矩阵同时对角化。故 $H_0$ 无重，根恰是 $H\setminus\{O\}$ 的所有不同横坐标。不要求知道每个根，也不要求按不可约因子分解。若像群只有原点，取 $H_0=1$。

## 3. 不列核点的商同源

将 [Vélu 平移和](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_full.pdf#page=66)按正负配对。令
$$
     h=\frac{H_0^2}{\gcd(H_0,f)},\qquad
     R=h'/h,\qquad s_j=\sum_{V\in H\setminus\{O\}} x(V)^j .
$$
$h$ 按完整重数记录所有横坐标，二扭点恰取一次。$s_0=\deg h$，$s_1,s_2,s_3$ 用 Newton 和取得，无须除以特征。商曲线与规范映射为
$$
\begin{aligned}
     A'&=A-5(3s_2+A s_0),\\
     B_1'&=B_1-7(5s_3+3A s_1+2B_1s_0),\\
     U(x)&=(1+s_0)x-s_1-f'(x)R(x)-2f(x)R'(x),\\
                       (x,y)&\longmapsto (U(x),y U'(x)).
\end{aligned}                                                     \tag{3}
$$
在核点取原点。具体地，对于横坐标 $z$ 的一对相反核点，平移后减去原横坐标的两项之和为 $2f'(z)/(x-z)+4f(z)/(x-z)^2$。二扭点只有第一部分的一半。把 $f(z),f'(z)$ 按 $z-x$ 展开并用 $R=\sum_V1/(x-x(V))$ 即得 (3)。核群仅有原点时公式退化为恒等映射。

## 4. 费用及实例

试除至 $B$ 即可完整移除 $4q-t^2$ 中的小素数。若 $D_K\le B$，也可先按 $D'=3,4,\ldots,B$ 试基本判别式和 $(4q-t^2)/D'$ 是否完全平方，基本判别式用小规模试除判断。分解 $f_\pi$ 时只需记录素数幂至多 $B$ 的部分。依次对每个这样的 $m=\ell^{v_\ell(f_\pi)}$ 作 (1) 至 (3)。每次固定维代数运算、商代数线性代数和幂运算均是 $n,m$ 的固定次多项式。每一步得到的模型和输入点都在原域内。改变模型之前先处理原群阶中所有至多 $B$ 的素因子，保留下来的分量经每一步仍单射。最终按实际阶合并，并在最初的曲线上检验。

[固定小例](../../../../experiments/ec-dlog/research/test_cm_image.py)在十一组输入上比较逐边上升和 (1) 的直接计算，含 $m=8,9,10,12,14$ 的情况。特征 $73$ 的两条曲线同有 $f_\pi=8$，实际的核阶分别是八和二。所有商曲线均与要到达的模型在原域同构，在剩余分量上的 $707$ 次解集比较全部吻合，见[记录](../../../../experiments/ec-dlog/research/test_cm_image.log)。本篇没有把任意大素数幂的扭点运算计为多项式位时间。

## 5. 只升到指定高度

实际上 (1) 对任意 $m\mid f_\pi$ 都有用。保留 $a=(t-e f_\pi)/2$，不再要求 $m$ 与余因子互素。令 $\ell\mid m$，$j=v_\ell(m)$，$F=v_\ell(f_\pi)$，$h=v_\ell(f_\pi/f_E)$。记更新后的高度为 $h'$。则
$$
       v_\ell(|H|)=\max(0,j-h),\qquad h'=\max(h,j),\qquad
                f_{E'}=\gcd(f_E,f_\pi/m).                         \tag{4}
$$
确实，第一节的像群论证只在 $\ell^j$ 扭点上作就得到第一个等式。若 $j\le h$，该处为平凡核，高度不动。若 $j>h$，第一节的提升论证给出 $h'\ge j$。另一方面该处的核是阶为 $\ell^{j-h}$ 的循环群，其唯一各阶子群均在 Frobenius 下稳定。可在证明中分解为 $j-h$ 条有理 $\ell$ 同源，每步高度至多增加一，故 $h'\le j$。其他素数的高度保持不变，逐个比较赋值得到最后一式。

因此可以在每个 $\ell\le B$ 上只取 $f_\pi$ 中不超过 $B$ 的最大 $\ell$ 幂。记这些幂的乘积为 $m_*$。实际运算逐个做，并未列出 $E[m_*]$。当
$$
                    D_K\gcd(f_E,f_\pi/m_*)^2\le B                 \tag{5}
$$
时，剩下的序已可用[原点重构](cm-formal.md)。这允许一些本来无法逐一列举全部扭点的高层。例如 $f_\pi$ 含 $2^F$，当前高度为零，若 $2^{F-1}\le B<2^F$，取 $2^{F-1}$ 后该处仅余导子二。在其他素因子处理后，若 $4D_K\le B$ 就已足够。条件 (5) 在定理证明中使用，实际只须对最终模型进行低次数重构与验收。

另对特征 $73,233,439,349$ 做了二十二组部分上升，逐步比较核阶和更新后的实际高度。包括 $j<h$、$j=h$ 和 $h<j<F$。在前两种情况下，商同源是该素数处的同构。这里即使没有到达最大序，也获得了明确的前处理界。
