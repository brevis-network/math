# 普通 theta 乘积的支撑限制与扭点平均

这里考察能否在[斜率分段](sector.md)之前消去多个倍乘商。第一节给出一类表示的必要条件。第二节给出一个精确的扭点平均公式，其中额外乘子确实是普通 theta，但每个扭点另有一个依赖其坐标的归一化因子。这两项结果均未改进现有位时间界。

## 1. 尖点处的支撑限制

设 $k$ 为任意域，$T_\ell=\ell(\ell-1)/2$，并记
$$
\Theta(Z,t)=\sum_{\ell\in\mathbb Z}(-1)^\ell t^{T_\ell}Z^\ell,\qquad
D_b(Z)=1+Z+\cdots+Z^{b-1},\qquad
H_b(Z,t)=\frac{\Theta(Z^b,t)}{\Theta(Z,t)} .
$$
由 Jacobi 三重积，在 $k[Z^{\pm1}][[t]]$ 中有
$$
H_b(Z,t)=D_b(Z)U_b(Z,t),\qquad
U_b=\prod_{n\ge1}
\frac{(1-t^n Z^b)(1-t^n Z^{-b})}
     {(1-t^n Z)(1-t^n Z^{-1})},\qquad U_b(1,t)=1 .
\tag{1}
$$
特别地 $H_b(1,t)=b$。此处不要求 $b$ 与特征互素。

令 $\mathbf Z$ 为一组 Laurent 变量，$v_i\in\mathbb Z^r$，$b_i\ge1$。假设存在有限交换群 $A$ 和同态 $\pi:\mathbb Z^r\to A$，使
$$
(j_i)_i\longmapsto\sum_i j_i\pi(v_i),\qquad 0\le j_i<b_i
$$
给出到 $A$ 的双射。独立变量可取 $v_i=e_i$ 和 $A=\prod_i\mathbb Z/b_i\mathbb Z$。共用一个变量的完整乘法链可取 $v_i=\prod_{j<i} b_j$，$A=\mathbb Z/(\prod_i b_i)\mathbb Z$。后一情形还可以直接将各商约成 $H_{\prod b_i}(Z,t)$。

对 $G\in k[\mathbf Z^{\pm1}]((t^{1/L}))$，令
$$
F(\mathbf Z,t)=G(\mathbf Z,t)\prod_i H_{b_i}(\mathbf Z^{v_i},t).
$$
把 $\mathbf Z^v$ 逐项映到群代数 $k[A]$ 的基元 $[\pi(v)]$，记该映射为 $\rho$。由双射，所有 $D_{b_i}$ 的乘积映到 $\sum_{a\in A}[a]$。任何群元素乘上这个和都保持它不变。因此由式 (1) 得到全级数恒等式
$$
\rho(F)=G(\mathbf 1,t)\sum_{a\in A}[a].
\tag{2}
$$
即使特征整除 $|A|$，右侧的每个基元仍有相同的系数。若 $G(\mathbf 1,t)\ne0$，取其首阶 $m$，则 $[t^m]F$ 至少含 $|A|=\prod_i b_i$ 个不同的 Laurent 单项式。

**必要条件。** 假设 $F$ 写成 $N$ 项之和，每项形如
$$
t^{a_j}c_j(t)\,\mathbf Z^{u_j}
\prod_{\ell=1}^{h_j}
 \Theta\!\left(t^{\delta_{j\ell}}\alpha_{j\ell}(t)\mathbf Z^{w_{j\ell}},
                     t^{\lambda_{j\ell}}\right),
\qquad h_j\le h.
\tag{3}
$$
这里 $c_j,\alpha_{j\ell}$ 是不含 $\mathbf Z$ 的 $k[[t^{1/L}]]$ 单位，$\lambda_{j\ell}\ge1$，$0\le\delta_{j\ell}<\lambda_{j\ell}$，所有有理幂的分母均整除 $L$。平移超出该范围时可先用 theta 的准周期公式，把所得单项式归入外部因子。若每项 $a_j\ge m-\Delta$，$\Delta\ge0$，则
$$
\prod_i b_i\le N\left(3+2\sqrt{2\Delta}\right)^h.
\tag{4}
$$
当 $\Delta=0$ 时有更强的 $\prod_i b_i\le N2^h$。

事实上，某因子的下标 $n$ 贡献的起始阶为 $\lambda T_n+\delta n\ge T_{|n|}\ge0$。能参与 $t^m$ 的下标必须满足 $|n|\le1+\sqrt{2\Delta}$。当 $\Delta=0$ 时只有 $n=0,1$ 可能参与。固定全部下标后，单位的级数系数只能改变标量。将每项的单项式数相加，与式 (2) 比较即得结论。证明只使用指定阶的系数，因此该阶仍在精度范围内的截断恒等式也适用。

例如对 $d$ 个 $Y$ 倍商的完整链，若 $\log_2(Y^d)=n+o(n)$、$\log_2 N=O(\sqrt{n\log n})$、$h=O(\sqrt n)$，则式 (4) 迫使 $\Delta\ge2^{\Omega(\sqrt n)}$。这排除了 $G(\mathbf1,0)\ne0$ 且每项都在尖点整的直接短展开。若只知道乘子在目标光滑曲线的零点处非零，未必有 $G(\mathbf1,0)\ne0$。本估计也没有排除容许 $\Delta$ 达 $Y^2$ 的相消、联合壳权或只在特定有限域输入上成立的公式。

## 2. 扭点投影需要的归一化

假设 $b\ge2$ 在 $k$ 中可逆，允许扩域取本原 $b$ 次单位根 $\zeta$。置 $h_0^b=t$，取不定元 $\alpha$。对 $0\le u,v<b$ 定义
$$
G_{uv}(Z)=Z^v\Theta(\alpha\zeta^u h_0^v Z^b,t),\qquad
Z_{rs}=\zeta^r h_0^s\quad(0\le r,s<b).
$$
$Z_{rs}$ 表示 Tate 乘法坐标中的 $b$ 扭点。直接换下标有
$\Theta(t^j W,t)=(-1)^j t^{-T_j}W^{-j}\Theta(W,t)$，故
$$
G_{uv}(Z_{rs})=(-1)^s t^{-T_s}\alpha^{-s}
                 \zeta^{rv-su}G_{uv}(1).
\tag{5}
$$
$G_{uv}(1)$ 在 $h_0=0$ 处的常数项为 $1-\alpha\zeta^u$（$v=0$）或 $1$（$v>0$），均为单位。

若 $F=\sum_{u,v}a_{uv}G_{uv}$ 在除 $1$ 外的全部这些扭点上为零，则对式 (5) 作有限 Fourier 反演得到
$$
a_{uv}G_{uv}(1)=F(1)/b^2\qquad(0\le u,v<b).
\tag{6}
$$
反过来也成立。仅有扭点下标的均匀计数并不满足式 (6)。例如当 $a_{uv}=1$ 时，在 $Z_{0,1}=h_0$ 处，该和的常数项为 $b\ne0$。

归一化后的额外乘子是一个普通 theta 除以固定标量。
$$
\boxed{\displaystyle
\frac1{b^2}\sum_{u,v=0}^{b-1}
 \frac{Z^v\Theta(\alpha\zeta^u h_0^v Z^b,t)}
      {\Theta(\alpha\zeta^u h_0^v,t)}
 =
 \frac{H_b(Z,t)}{b}\,
 \frac{\Theta(\alpha^b Z,t)}{\Theta(\alpha^b,t)} .}
\tag{7}
$$

**证明。** 先在复数上取 $0<|t|<1$ 及避开分母零点的 $\alpha$。两边在 $\mathbb C^\times$ 全纯，右边商的表观极点由式 (1) 消去。两边都满足
$$
f(tZ)=(-1)^b t^{-T_b}\alpha^{-b}Z^{-b^2}f(Z).
$$
比较 Laurent 系数可知该空间的维数至多为 $b^2$，因为每个模 $b^2$ 的指数类只需给定一个系数。由式 (5)，$b^2$ 个 $G_{uv}$ 的扭点取值矩阵是 Fourier 矩阵左右乘可逆对角阵，故它们是基，扭点取值唯一决定该空间中的函数。式 (7) 左边在 $1$ 处为一，在其余扭点处为零。右边由式 (1) 和 $\Theta(t^s,t)=0$ 有相同的值。由此得到复恒等式。清除分母后逐阶比较，系数在整数圆分环上是关于 $\alpha,Z$ 的 Laurent 多项式，因此也得到形式恒等式，继而可约化到任意上述特征。$\square$

式 (7) 的乘子在 $Z=1$ 处为 $1/b$。对一列独立变量，若使用这些 $G_{uv}$ 的张量积，并要求在扭点笛卡尔积上只保留原点，则式 (6) 逐轴成立，归一化因子变成相应的乘积。尚缺少的是一种在联合格和中低成本实现这些不同倒数的方法。逐坐标遍历全部扭点需要 $\prod_i b_i^2$ 项，而直接展开每个倒数又会带回几何级数的方向条件。这个限制只针对该组特征基及上述取值要求。
