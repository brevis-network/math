# 由总迹分拆整数块及主常数

令 $q=p^a$，$n=3+\lceil\log_2 q\rceil$，$X=\sqrt{n\log_2 n}$。这里沿用[联合窗口算法](joint-windows.md)的一般特征手写上界。对一条给定曲线先计算群阶 $N$，取 $T=q+1-N$。以下检查只需要 $q,N$，都在多项式位时间内完成。既不提供小域方程也不提供群阶分解。结论对通过检查的整条曲线上**任意** $P,Q$ 成立。

## 1. 可以检验的条件

对 $M\mid a$，令 $q_0=p^{a/M}$。用整多项式
$$
 R_0(x)=2,\quad R_1(x)=x,\quad R_{j+2}(x)=xR_{j+1}(x)-q_0 R_j(x).
$$
检查是否存在整数 $t$ 满足
$$
                   t^2\le4q_0,\qquad R_M(t)=T.                    \tag{1}
$$
若有，得到下列时间常数上界及 $2^{O(\sqrt n)}$ 工作位。
$$
                 c\le\sqrt{12\,\varphi(M)/M}.                   \tag{2}
$$
另作一次检查。若 $t^2=4q_0$ 则直接通过。否则要有平方自由正整数 $b$ 及正整数 $u$ 使得
$$
       4q_0-t^2=b u^2,\qquad f\mid M,\quad
       f=\begin{cases} b& b\equiv3\pmod4,\\4b&\text{其他情形}.\end{cases} \tag{3}
$$
通过后加强为
$$
                 \boxed{\quad c\le\sqrt{6\,\varphi(M)/M}.\quad} \tag{4}
$$
当 $M$ 随输入变化时，(2)、(4) 的含义是 $\log_2 T_{\rm bit}/X$ 不超过右侧加一个一致的 $o(1)$。$M=1$ 总有第一项候选，故可在同一算法中取最好的已核实分块。未用 GRH。下表列出某些次数的充分界，第二列不要求 (3)。

| $M$ | 只用 (1) | 同时通过第二次检查 |
| ---: | ---: | ---: |
| 2 | $\sqrt6$ | $\sqrt3$ |
| 3 | $2\sqrt2$ | $2$ |
| 4 | $\sqrt6$ | $\sqrt3$ |
| 5 | $\sqrt{48/5}$ | $\sqrt{24/5}$ |
| 6 | $2$ | $\sqrt2$ |
| 7 | $\sqrt{72/7}$ | $6/\sqrt7$ |

第二列所需的消去数构造沿用[短消去数第 6 节](short-orders.md)。这里改为处理该分解的全部块，并给满足 (3) 时最大块再减半的证明。表中第二次检查可能对某个 $M$ 仅在重根情形通过。

## 2. 核算任意消去数及非互素的情况

设 $1\le A\le N$ 已证实消去 $P$。先查 $[A]Q=O$，失败即无解。令 $l=3+\lceil\log_2 A\rceil$。由[消去数规模的分析](../paper/orders.tex)及[联合窗口定理](joint-windows.md)，原域上的求解及定阶可取
$$
 n^{O(1)}2^{(\sqrt{12}+o(1))\sqrt{l\log_2 l}}
       \quad\text{位时间},\qquad n^{O(1)}2^{O(\sqrt l)}\quad\text{工作位}.    \tag{5}
$$
确实，若 $A\le n$ 就直接比较。否则 $\log_2 n<l$。取标量轴数 $O(\sqrt l)$、倍乘块数 $d\sim\sqrt{12}\sqrt{l/\log_2 l}$。原域的次数界按 $l$ 选，辅助素数的位长 $O(\sqrt l+\log n)$。各层壳数与阻尼参数仍按原消去数推导取值，所需格质量对数、输入位长和精度数值为 $l^{O(1)}$。对联合窗口定理取规模参数 $l$，尺度组数为 $l^{(1/2+o(1))d}$。所用空间指数中的 $d\log\log l=o(\sqrt l)$。辅助素数和幂基升降产生的 $n^{O(1)}$ 未按 $d$ 乘幂，故 (5) 对 $n$ 一致。$2$ 与 $p$ 的幂部分按[一般输入规约](../paper/algorithm.tex)单独处理。

对 $A=A_1\cdots A_h$ 不要求各块互素。写 $A=A_1 B$。先以 $A_1$ 为消去数对 $[B]P,[B]Q$ 求解，返回首解 $x$ 和基点阶 $r$。全部候选恰为 $x+rj$，$j\ge0$。新点 $[r]P,Q-[x]P$ 均被 $B$ 消去。递归取得首解 $j_0$ 和阶 $s$ 后，原来的首解是 $x+rj_0$，阶是 $rs$。任一步无解时原问题也无解。等式 $[0]P=O$ 等情形照常成立，零点的阶为一。省略值为一的块。实际工作仅需 $O(n)$ 次单块求解，最后复核点等式。若有效最大块有 $l_*\le\rho n+o(n)$ 位，由 (5) 得
$$
                    c\le\sqrt{12\rho}.                            \tag{6}
$$
还可以按块大小递增地试其前缀积是否已消去 $P$。如果成立，只需对该前缀检查 $Q$ 并求解。

## 3. 普通的圆分块

[扩域点数公式，Silverman 第 V 章定理 2.3.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=159)说明，若群阶来自 $\mathbb F_{q_0}$ 上迹为 $t$ 的曲线扩张 $M$ 次，则 (1) 成立。算法只使用整数等式。它可按[整数差分与二分办法](short-orders.md#61-由-q-和-n-找到所有候选块)递归找出 (1) 的全部整数根。每层只递归到一次前向差分，差分的各个同号区间上用二分，次数、区间数和中间整数位数均为 $n^{O(1)}$。检查 (3) 时只试 $b\le M\le n$，可以直接试除及开平方。

设 $\alpha,\beta$ 是 $X^2-tX+q_0$ 的两根。对 $d\mid M$ 令
$$
 C_d=\Phi_d(\alpha)\Phi_d(\beta),\qquad
 \prod_{h\mid d} C_h=q_0^d+1-R_d(t).
$$
这里 $\Phi_d$ 是圆分多项式。两根模长为 $\sqrt{q_0}$，故 $C_d$ 是正整数。按 $d$ 递增作整除得到各块。由 (1) 知其乘积是 $N$。由 Möbius 乘积公式
$$
  \log C_d=\varphi(d)\log q_0+O(1),\qquad
  |O(1)|\le 2\sum_{j\ge1}-\log(1-2^{-j/2}).
$$
因为 $\varphi(d)\le\varphi(M)$，(6) 给出 (2)。若 $t^2=4q_0$ 则 $\alpha=\beta=t/2\in\mathbb Z$，每块直接分成相同的两个 $|\Phi_d(\alpha)|$。

## 4. 用平方根和结式将大块再分为两块

以下设 (3) 成立。对 $f\mid d$，取本原 $d$ 次复单位根 $\zeta$。在 $\mathbb Z[Z]/(\Phi_d)$ 构造 $H$ 满足 $H(\zeta)^2=-b$。对每个奇素数 $l\mid b$ 取
$$
  G_l(Z)=\sum_{a=1}^{l-1}\left(\frac{a}{l}\right) Z^{ad/l}.
$$
其值的平方是 $(-1)^{(l-1)/2}l$。的确，共轭给出因子 $(-1)^{(l-1)/2}$，而模长平方按比例 $a/a'$ 求和，比例一贡献 $l-1$，其余比例的内和均为 $-1$，合计得 $l$。这是[二次 Gauss 和的经典构造](https://people.math.harvard.edu/~landesman/assets/undergraduate-number-theory.pdf#page=111)。若 $b$ 偶，再乘 $Z^{d/8}+Z^{7d/8}$，其平方为二。如果当前平方的符号为正，再乘 $Z^{d/4}$。所需的 $8$ 或 $4$ 都整除 $d$，因奇数 $b\equiv3\pmod4$ 时符号已为负。可以直接检查 $H^2+b\equiv0\pmod{\Phi_d}$。

令
$$
    C_d^\pm=2^{-\varphi(d)}
               \operatorname{Res}_Z(\Phi_d(Z),t\pm uH(Z)-2Z).
                                                                    \tag{7}
$$
这是整数，因为 $(t\pm uH(\zeta))/2$ 满足首一整方程 $X^2-tX+q_0=0$，故 (7) 是代数整数的绝对域范数。成对的复共轭因子保证它们为正。逐根相乘有
$$
  (t+uH(Z)-2Z)(t-uH(Z)-2Z)\equiv4(Z^2-tZ+q_0)\pmod{\Phi_d},
       \qquad C_d^+ C_d^-=C_d .
$$
这里在整数域做除法，允许输入特征为二。所有 $d\le n$，逐次模首一多项式、构造的整数系数及 Sylvester 行列式的位长都有多项式界。例如未约化时最高次数为 $O(d\log(d+1))$，系数绝对值和至多 $4b$，$\Phi_d$ 的系数绝对值和至多 $2^d$，长除每降一次次数只增加 $O(d)$ 位。结式可用分数消元或无分数消元。

**为什么两个范数都不会太大。** 设 $U=(\mathbb Z/d)^\times$，$H(\zeta^a)=\chi(a)H(\zeta)$。由各个 Gauss 和的变量替换、$i$ 和 $\sqrt2$ 的显式式子，$\chi$ 为取 $\pm1$ 的乘法字符，且 $\chi(-1)=-1$。记 $\alpha=(t+uH(\zeta))/2$，$\beta=\bar\alpha$。将 $a$ 和 $-a$ 配对，得
$$
             C_d^\pm=\prod_{a\in U,\ \chi(a)=\pm1}|\alpha-\zeta^a|^2.
$$
对 $\psi=1,\chi$ 写 $S_\psi(j)=\sum_{a\in U}\psi(a)\zeta^{aj}$。有限 Fourier 正交性给出 $\sum_{j\bmod d}|S_\psi(j)|^2=d\varphi(d)$。模长在 $U$ 乘法轨道上恒定，而 $j$ 的稳定子满足 $v\equiv1\pmod{d/\gcd(j,d)}$，故大小至多 $\gcd(j,d)$。所以
$$
                  |S_\psi(j)|\le\sqrt{d\gcd(j,d)}\le\sqrt{dj}
                                   \quad(j\ge1).
$$
展开 $\log|1-\zeta^a/\alpha|$，因 $|\alpha|\ge\sqrt2$ 而绝对收敛。两种字符取平均给出
$$
 \left|\log C_d^\pm-\tfrac12\varphi(d)\log q_0\right|
 \le 2\sqrt d\sum_{j\ge1} 2^{-j/2}/\sqrt j=O(\sqrt d).               \tag{8}
$$
该估计允许 $q_0$ 固定而 $M$ 不断增加。

**未分拆的块。** 若 $d\mid M$ 且 $f\nmid d$，则 $2\varphi(d)\le\varphi(M)$。事实上从 $d$ 乘素数直到 $M$，每一步欧拉函数的倍数是该素数或其减一。只有从奇数乘一次二时倍数为一。若全程未达到二倍，则 $M=2d$ 且 $d$ 为奇数。此时 $f\mid M$ 且 $f$ 为奇数或四的倍数，必有 $f\mid d$，矛盾。结合 (8)，每个块的二进制位长至多 $\varphi(M)\log_2 q_0/2+O(\sqrt M+1)$。由 $M\le n$ 和 (6) 得到 (4)。

## 5. 底域特征可以任意大

对素数 $p>3$，以下两类曲线给出简单实例，$a\in\mathbb F_p^\times$。结论也适用于在相应扩域上点数相同的其他曲线。

* $p\equiv1\bmod4$，取 $y^2=x^3+ax$，若 $4\mid M$，则 $c\le\sqrt3$。
* $p\equiv1\bmod3$，取 $y^2=x^3+a$，若 $3\mid M$，则 $c\le2$。

下面直接检查 (3)。记 $\lambda$ 为二次字符，$\chi$ 为四次或三次字符，非平凡字符在零处取零。写 $J(\chi,\lambda)=\sum_z\chi(z)\lambda(1-z)$。有 $|J|^2=p$。例如对任一非平凡乘法字符，按上节同样的比例求和得 Gauss 和的模长为 $\sqrt p$。在两个 Gauss 和的积里按两个变量之和分组，和为零的部分因 $\chi\lambda$ 非平凡而消失，余下部分为 $J$ 乘 $\chi\lambda$ 的 Gauss 和。

四次情形按 $v=x^2$ 分组，纤维上的 $\sum\lambda(x)=\chi(v)+\bar\chi(v)$。再令 $v=-az$，因此底域迹是 $-\lambda(a)\chi(-a)J$ 与其共轭之和。该代数整数在 $\mathbb Z[i]$ 中，范数为 $p$。故 $4p-t^2=4u_0^2$，$u_0\ne0$。三次情形按 $v=x^3$ 分组，纤维大小为 $1+\chi(v)+\bar\chi(v)$。常数一乘 $\lambda(v+a)$ 的总和为零，其余照上式得到迹。此时范数为 $p$ 的元素在 $\mathbb Z[\zeta_3]$ 中，故 $4p-t^2=3u_0^2$ 且 $u_0\ne0$。这样 (3) 的 $f$ 分别是四和三，代入 (4) 即得两项界。

另取底域 $11$ 上 $y^2=x^3+x+9$，直接计数为八，故 $t=4$、$4q_0-t^2=7\cdot2^2$。当 $7\mid M$ 时，(4) 得 $c\le6/\sqrt7$。$M=7$ 的具体分块为
$$
        N=19\,478\,488=8\cdot 743\cdot3277,\qquad C_7=2\,434\,811.
$$
当 $q_0=13,t=6,M=4$ 时，$N=28\,800=8\cdot20\cdot10\cdot18$，各块并不两两互素。这里的有限数值只说明分块，不用于推断实际运行时长。

## 6. 核验范围

[Lean 源码](../../../../lean/ec-dlog/research/CyclotomicBlocks.lean)核对欧拉函数减半、两因子乘积恒等式以及不互素分块在交换群上的递归、最小非负解和拒绝情形，见 [11 项报告](../../../../lean/ec-dlog/research/CyclotomicBlocks.log)。数域范数、解析界和整条算法未形式化。运行 `sage -python research/test_cyclotomic_blocks.py` 可核对[固定测试](../../../../experiments/ec-dlog/research/test_cyclotomic_blocks.log)。包括 186 组平方根及字符、7,452 组三元组、3,290 个拆分块、34 个扩域直接点数和 2,098 个三次或四次字符例。三元组覆盖 Hasse 范围的整数迹，未假定每个整数都能由底域曲线实现。
