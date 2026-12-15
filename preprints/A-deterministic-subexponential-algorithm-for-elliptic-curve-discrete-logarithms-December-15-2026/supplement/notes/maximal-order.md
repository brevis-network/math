# 素数阶普通椭圆曲线的最大嵌入度

设 $p,r$ 为不同素数，$E/\mathbb F_p$ 满足 $\#E(\mathbb F_p)=r$。嵌入度
$$
k=\operatorname{ord}_r(p)=\min\{j>0:r\mid p^j-1\}
$$
至多为 $r-1$。下面证明，最大值在无穷多个普通素数阶实例上取到。证明不需要 GRH，也不需要固定底数的 Artin 原根猜想。所计对象是有序素数对 $(p,r)$，每对可用 Waterhouse 定理实现为曲线。

记 $A(X,H)$ 为满足
$$
X<p,r\le 2X,\qquad 0<|p-r|\le H,\qquad
\operatorname{ord}_r(p)=r-1
$$
的有序素数对数目。全文 $\log$ 为自然对数，字母 $\ell$ 专指素数，隐常数不依赖 $X$。下表各式对充分大的 $X$ 成立。

| 结论 | 无条件下界 | 所需工具 |
|---|---|---|
| 每个固定整数 $m\ge 2$，取 $H=X^{1/m}$ | $A(X,H)\gg_m XH/(\log X)^4$ | 线性筛、二次互反律、整数乘积计数 |
| $H=\sqrt X$ | $A(X,H)\asymp XH/(\log X)^2$ | Burgess 界及上界筛 |
| 存在固定常数 $K$，取 $H=(\log X)^K$ | $A(X,H)\gg XH/(\log X)^4$ | 四维上界筛及乘积计数 |

第一行 $m=2$ 已足以说明显式扩域方法的限制。第二行说明在这一宽度的素数对中，最大嵌入度占正比例。第三行说明即便 Frobenius 迹在输入位长的某个固定多项式之内，嵌入度仍可最大。后两行分别独立加强第一行。

## 1. 对有限域方法的含义

对上表的任意一对素数，$t=p+1-r$ 是奇数，$0<|t|\le 1+\sqrt X<2\sqrt p$ 且 $p\nmid t$。由 [Waterhouse 定理 4.1 第 1 项](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf#page=17)，存在迹为 $t$ 的普通曲线。它的有理点群恰为素数阶 $r$，且 $r\sim p$。

若存在从此群到 $\mathbb F_{p^d}^{\times}$ 的非平凡群同态，必有 $r-1\mid d$。进一步，任一非平凡表示 $C_r\to\mathrm{GL}_d(\mathbb F_p)$ 都满足 $d\ge r-1$。事实上，生成元矩阵被无重根的 $T^r-1$ 零化，非平凡性保证其有一个本原 $r$ 次单位根特征值。该特征值在 $\mathbb F_p$ 上的 Frobenius 轨道长 $k=r-1$，故其最小多项式次数为 $r-1$。同理，任一非常值、周期为 $r$ 的 $\mathbb F_p$ 值序列的全部循环移位至少张成 $r-1$ 维空间，因为移位在该空间上给出上述表示。

因此，按稠密幂基、每个系数固定宽度写出一个完整的配对目标域元素，已需 $\Omega(r\log p)$ 位，超过任意固定 $c$ 的 $L_p[1/2,c]$。这是针对显式表示与线性移位模型的限制。它不排除专用压缩表示、只计算某个投影的算法、其他特征的辅助环或者一般的坐标算法。

一个可直接核算的例子是 $\mathbb F_{19}$ 上的 $y^2=x^3-x+4$。非奇异性判据中的 $4(-1)^3+27\cdot4^2\equiv10\bmod19$。右边为非零平方的横坐标恰为 $0,1,3,4,6,7,10,14,15,17,18$，其余八个横坐标处均为非平方。加上无穷远点，得到 $r=23$，$t=-3$。因 $19\equiv-4\bmod23$ 为二次非剩余且不等于 $-1$，其阶是 $22$。

## 2. 线性筛准备

置 $L=\log X$，$\delta=1/12$，$z=X^\delta$，$D=X^{1/3}$。令 $\mathcal P$ 为 $(X,2X]$ 中满足 $r\equiv3\pmod4$ 且 $(r-1)/2$ 的所有素因子均不小于 $z$ 的素数。则
$$
|\mathcal P|\gg X/L^2. \tag{1}
$$

为核对参数，取有限序列 $\mathcal A=\{(r-1)/2:X<r\le2X,\ r\equiv3\pmod4,\ r\text{ 为素数}\}$。对奇的无平方因子整数 $d$，条件 $d\mid(r-1)/2$ 给出模 $4d$ 的一个可逆剩余类，由 $r\equiv3\bmod4$ 与 $r\equiv1\bmod d$ 唯一确定。因此
$$
|\mathcal A_d|=M g(d)+R_d,\qquad
M=\tfrac12\int_X^{2X}\frac{dt}{\log t},\qquad
g(d)=1/\varphi(d).
$$
只筛奇素数。因 $4D<\sqrt X/L^B$ 对每个固定 $B$ 最终成立，在 $2X$、$X$ 两个端点用 Bombieri–Vinogradov 定理得到
$$
\sum_{\substack{d<D\\ d\ {\mathrm{odd,\ squarefree}}}}|R_d|\ll X/L^5.
$$
可参阅 [Bombieri《Le grand crible》§7 定理 17](https://www.numdam.org/item/AST_1987__18__1_0.pdf) 和 [Harper 定理 7.1 的素数计数形式](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11)。

因 $g(\ell)=1/(\ell-1)=1/\ell+O(\ell^{-2})$，Mertens 乘积估计给
$$
V(z)=\prod_{2<\ell<z}\bigl(1-g(\ell)\bigr)\asymp1/\log z,\qquad
\frac{V(w)}{V(z)}
\le \frac{\log z}{\log w}\left(1+O(1/\log w)\right)
\quad(2\le w<z).
$$
后式验证了 [Iwaniec《Rosser's sieve》定理 1](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=#page=2) 的条件 (1.3)，取筛维数 $\kappa=1$。以原文的 $y=D$ 用式 (1.5)，此时 $s=\log D/\log z=4$，下界主项为 $M V(z)(f_1(4)+o(1))$。由原文式 (1.8)–(1.9) 与第 176 页表 2，或 [Tao 的线性筛公式 (11)–(13)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)，有 $f_1(4)=e^\gamma\log(3)/2>0$。余项 $O(X/L^5)$ 小于主项，故得 (1)。

## 3. 从二次非剩余到原根

将 $(X,2X]$ 划为 $J=\lceil X/H\rceil$ 个长至多 $H$ 的区间。设每区间中 $\mathcal P$ 的元素数为 $n_i$，总数 $N=|\mathcal P|$。对 $H/L^2\to\infty$，同区间内不同素数的无序对数至少为
$$
\sum_i\binom{n_i}{2}\ \ge\ \tfrac12(N^2/J-N)\ \gg\ XH/L^4. \tag{2}
$$
每对素数均为 $3\bmod4$，二次互反律唯一选出使 $\left(\frac pr\right)=-1$ 的方向。设 $e=(r-1)/\operatorname{ord}_r(p)$。由 Euler 判别法，$e$ 是奇数。若 $e>1$，则有素数 $\ell\mid e$ 且 $\ell\ge X^\delta$，于是
$$
p-r\bmod r\in G_{r,\ell}=\{u\in\mathbb F_r^\times:u^{(r-1)/\ell}=1\},
\qquad |G_{r,\ell}|\le 2X^{1-\delta}. \tag{3}
$$
对固定 $r$，满足 (3) 的候选 $\ell$ 只有 $O(1)$ 个，因为它们是 $r-1$ 中不小于 $X^\delta$ 的素因子。

固定 $m\ge2$，取 $H=X^{1/m}$。对固定的 $r,\ell$ 和固定符号，收集 (3) 中的 $h=p-r$，记集合为 $S$。任意 $m$ 个元素之积绝对值在 $[1,X]$，符号固定，故模 $r>X$ 可唯一恢复这个整数。其剩余类在 $G_{r,\ell}$ 中。每个整数积 $n$ 的有序表示数至多为 $\tau_m(|n|)$，即分成 $m$ 个正整数之积的有序方法数。对固定 $m$ 有 $\tau_m(n)\le\tau(n)^{m-1}=n^{o(1)}$，直接逐个选择前 $m-1$ 个因子即可。由此
$$
|S|^m\le 2X^{1-\delta+o(1)},\qquad
|S|\le H X^{-\delta/m+o(1)}.
$$
对 $r,\ell$ 和两个符号求和，不能成为原根的方向共 $o(XH/L^4)$，从 (2) 扣除即证第一行。

## 4. 在 $\sqrt X$ 宽度上达到正比例

这里令 $H=\sqrt X$，用一个固定大常数 $B$ 替换随 $X$ 增长的筛界 $z$。由固定模数 $4\prod_{2<\ell\le B}\ell$ 的素数定理，$3\bmod4$ 且 $r-1$ 没有不超过 $B$ 的奇素因子的素数在 $(X,2X]$ 中有
$$
(1+o_B(1))\frac{X}{2L}\prod_{2<\ell\le B}
\left(1-\frac1{\ell-1}\right)
\gg\frac{X}{L\log B}
$$
个。先固定 $B$，再令 $X$ 增长，下界的隐常数绝对。分箱和定向得到至少 $cXH/(L^2(\log B)^2)$ 对，$c>0$ 绝对。

对每个素数 $r\in(X,2X]$ 及素因子 $\ell\mid r-1$，估计 $[r-H,r+H]$ 中模 $r$ 落入 $G_{r,\ell}$ 的素数个数。取模 $r$ 的阶为 $\ell$ 的乘法特征 $\chi$，包括主特征在内的所有特征均在 $r$ 的倍数处取零。子群指示函数为 $\ell^{-1}\sum_{j=0}^{\ell-1}\chi^j$。对 $1\le d<D_0=X^{1/32}$，在该区间内要求整数 $n$ 为 $d$ 的倍数，代入 $n=du$。主特征贡献 $2H/(\ell d)+O(1)$，其余特征分别在长 $2H/d+O(1)$ 的区间上求和。用 [Burgess 界的显式版本，Treviño 定理 1](https://campus.lakeforest.edu/trevino/Burgess.pdf#page=2)，取其中的参数为 $2$，得
$$
\#\{r-H\le n\le r+H:d\mid n,\ n\bmod r\in G_{r,\ell}\}
=\frac{2H}{\ell d}+O\!\left(1+(H/d)^{1/2}X^{3/16}L^{1/2}\right).
$$
这里常数与 $\ell$ 无关，因为特征和取了平均。对 $d<D_0$ 的误差绝对值求和至多
$$
O\!\left(D_0+H^{1/2}D_0^{1/2}X^{3/16}L^{1/2}\right)
=O(X^{29/64}L^{1/2}).
$$
现在对满足子群条件的整数用 Iwaniec 定理 1 式 (1.4) 筛掉小素因子，取 $g(d)=1/d$，水平 $D_0$，筛界 $D_0^{1/4}$。目标素数均大于筛界。因此其个数至多
$$
C\frac{H}{\ell L}+O(X^{29/64}L^{1/2}), \tag{4}
$$
其中 $C$ 绝对。

若定向后的 $p$ 不能成为原根，则某个 $\ell>B$ 整除指数 $e$，故 $p\bmod r\in G_{r,\ell}$。这里无需 (3) 对子群大小的上界。对 $\ell\le X^{1/3}$ 用第 2 节的 Bombieri–Vinogradov 定理，对更大的 $\ell$ 利用每个 $r-1$ 至多有 $O(1)$ 个这样的素因子，得到
$$
\begin{aligned}
\sum_{\substack{X<r\le2X\\r\ {\mathrm{prime}}}}
\sum_{\substack{\ell\mid r-1\\\ell>B}}\frac1\ell
&\ll \frac X L\sum_{\ell>B}\frac{1}{\ell(\ell-1)}
     + X/L^5+X^{2/3}\\
&\ll \frac{X}{B L}+o(X/L).
\end{aligned}
$$
式 (4) 的误差共至多 $O(X^{1+29/64}L^{3/2})=o(XH/L^2)$，这里给每个 $r$ 都允许 $O(L)$ 个素因子。故例外不超过 $(C'/B+o(1))XH/L^2$。选择 $B$ 足够大使 $C'/B<c/(2(\log B)^2)$，即得下界。上界由对不带子群条件的同一区间用一维上界筛得 $O(H/L)$ 个素数，再乘 $O(X/L)$ 个 $r$ 得到。整个正比例结论只涉及有序素数对，未按曲线同构类数加权。

## 5. 将间距缩小到位长的固定多项式

本节重新采用第 2 节的 $\mathcal P$、$\delta=1/12$、$z=X^\delta$。取 $H=L^K$，最后固定足够大的 $K$。需要控制有多少素数对集中在某些特殊差值上。

对整数 $2\le h\le H$，令 $N_h$ 为 $r,r+h\in\mathcal P$ 的对数。令
$$
W(h)=\prod_{\substack{\ell\ge5\ {\mathrm{prime}}\\\ell\mid h(h^2-1)}}(1+10/\ell).
$$
我们先证以下两个估计，
$$
N_h\ll \frac{X}{L^4}W(h),\qquad
\sum_{2\le h\le H}W(h)^2\ll H. \tag{5}
$$

对 $X<n\le2X$ 筛整数 $n(n-1)(n+h)(n+h-1)$ 的素因子 $5\le\ell<z$。每个目标 $r$ 都能通过。被排除的剩余类数 $\nu_\ell$ 至多为 $4$，且若 $\ell\nmid h(h^2-1)$ 则正好为 $4$。故 $g(\ell)=\nu_\ell/\ell$ 满足维数 $4$ 的乘积上界，条件 (1.3) 中的常数与 $h$ 无关。对无平方因子 $d$，中国剩余定理给出的计数误差至多为 $4^{\omega(d)}$，其中 $\omega(d)$ 为不同素因子的个数。在 $D=X^{1/3}$ 以下其总和为 $O(D(1+\log D)^3)$，因为可用 $\tau_4(d)$ 控制并对前三个因子求调和和。由 Iwaniec 定理 1 式 (1.4) 的四维上界，主项至多为绝对常数乘以
$$
X\prod_{5\le\ell<z}(1-\nu_\ell/\ell)\ll XW(h)/L^4.
$$
这里用了 $\nu_\ell\ge2$ 和 $(1-2/\ell)/(1-4/\ell)\le 1+10/\ell$。这证明第一个估计。

第二个估计可直接展开乘积。对 $\ell\ge5$，$(1+10/\ell)^2\le1+40/\ell$。对只含 $\ell\ge5$ 的无平方因子 $d$，条件 $d\mid h(h^2-1)$ 占模 $d$ 至多 $3^{\omega(d)}$ 个类。记 $\sum'$ 为这些 $d$ 上的求和，则
$$
\sum_{2\le h\le H} W(h)^2
\le H\sum_d'\frac{120^{\omega(d)}}{d^2}
   +\sum_{d\le H^3}'\frac{120^{\omega(d)}}d
\ll H+(1+\log H)^{120}\ll H.
$$
第一项的欧拉乘积绝对收敛，第二项由 Mertens 估计得到。$h=1$ 不会出现，因为两个素数均为奇数。

取 $\eta=\delta/8$，再取一个与 $K$ 无关的小常数 $a>0$。定义 $u(h)$ 为 $h$ 中所有不超过 $H^a$ 的素因子按重数相乘所得的部分。由 Mertens 估计
$$
\sum_{h\le H}\log u(h)
\le H\sum_{\ell\le H^a}\frac{\log \ell}{\ell-1}
\ll a H\log H.
$$
于是 $u(h)>H^\eta$ 的差值至多 $O(aH/\eta)$ 个。对它们应用 (5) 和 Cauchy–Schwarz，至多损失 $O(\sqrt{a/\eta}\,XH/L^4)$ 对。先取 $a$ 足够小，保留 (2) 至少一半的对，再按第 3 节定向。

固定 $r,\ell$ 和符号，考察保留的、满足 (3) 的有符号差值集合 $S$。令 $m=\lfloor L/\log H\rfloor$，则 $H^m\le X<r$。每个有序 $m$ 重积的值由其剩余类和符号唯一确定。给定此积，其中大于 $H^a$ 的素因子按重数至多 $m/a$ 个，将它们分配给 $m$ 个位置至多有 $m^{m/a}$ 种方法。各位置的小因子部分可在 $[1,H^\eta]$ 内任取，故
$$
|S|^m\le 2X^{1-\delta}m^{m/a}H^{\eta m}.
$$
此时 $K$ 为固定常数，$L/(m\log H)=1+o(1)$ 且 $\log m/\log H\le 1/K$。若 $S$ 非空则
$$
\frac{\log |S|}{\log H}
\le 1-\delta+\eta+\frac1{aK}+o(1).
$$
选择固定 $K$ 使 $1/(aK)<\delta/8$、$K\delta/2>4$。于是 $|S|\le H^{1-\delta/2}$。总共至多有 $O(XH^{1-\delta/2})=o(XH/L^4)$ 个坏方向，所得下界即为第三行。这里先固定 $a$，再固定 $K$，最后令 $X$ 增大，未对给定的有限输入声称阈值。

## 6. 与已有结论的范围

[Balasubramanian–Koblitz 第 3 节](https://link.springer.com/content/pdf/10.1007/s001459900040.pdf#page=3) 对 Hasse 区间内小乘法阶的素数对给出上界，定理 2 进一步估计素数阶曲线中很小嵌入度的概率。[Pan–Sun 定理 1.11](https://arxiv.org/pdf/1406.5951#page=4) 在 GRH 下给出间距有界且彼此互为原根的连续素数串。这里证明的是一个方向的最大阶，不要求连续素数，不用 GRH，也未推出常数间距。以上证明由所引筛法和字符和定理推导，未对结论的首创性作认定。
