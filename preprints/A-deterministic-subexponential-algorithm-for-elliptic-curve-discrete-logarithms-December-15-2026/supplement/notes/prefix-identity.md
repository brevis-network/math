# 用完美周期椭圆网表示前缀计数

设 $E/\mathbb F_q$ 是光滑的长 Weierstrass 曲线，$q=p^f$，$G=\langle P\rangle$ 的阶为素数 $r>3$，并且 $r\nmid q(q-1)$。给定 $Q\in G$。以下给出一个域内恒等式，在 $G$ 上逐点表示 $\mathbf 1_{U=O}$。它只用到固定点的整数线性组合，允许 $p=2,3$。

取奇数 $3\le B<r$ 和 $d=\lceil\log_B r\rceil$。对整数 $0\le H\le r$，定义

$$
C(H)=\#\{0\le u<H\mid [u]P=Q\}.
$$

下文将 $C(H)$ 表成至多 $2d^2$ 个 $d$ 维整数盒上的和，所有和共用至多 $3d-1$ 个基点。每个被加项至多含 $4d-1$ 个网值与 $d$ 个正则化网商，另乘固定域元素的二次幂积。这里的因子数随 $d$ 增长。要推出时间界，仍需证明能联合求这些乘积的和。

## 1. 网函数和符号

对基点列 $\mathbf T=(T_1,\ldots,T_s)$，记

$$
S_v=\sum_{i=1}^{s}[v_i]T_i,\qquad
W(v)=\Psi_v(\mathbf T),\qquad
e_i(v)=2v_i^2-v_i\sum_j v_j,\qquad e_{ij}(v)=v_iv_j .
$$

本节用 $\mathbf e_i$ 表示第 $i$ 个标准基向量。以下总取 $T_i\in G\setminus\{O\}$，$T_i\ne\pm T_j$ 对 $i\ne j$ 成立。于是 $T_i$ 都不是二阶点，横坐标两两不同，各 $T_i+T_j$ 也非零。

用 [Stange 的定义 3.1、命题 3.8、4.3、定理 4.4、4.6 与推论 5.2](https://arxiv.org/pdf/0710.1316) 的网多项式。规定 $\Psi_0=0$，一元情形记 $\psi_m=\Psi_{(m)}$，取 $\psi_1=1$ 与 $\psi_2=2y+a_1x+a_3$。复数上的约定为

$$
\Psi_v(\mathbf T)=
\frac{\sigma(\sum_i v_i z_i)}
     {\prod_i\sigma(z_i)^{e_i(v)}\prod_{i<j}\sigma(z_i+z_j)^{e_{ij}(v)}} ,
\qquad 2y+a_1x+a_3=-\wp'(z).
$$

使用下列性质。

1. $W(v)=0$ 当且仅当 $S_v=O$。$W(-v)=-W(v)$。
2. 若 $T_i=[c_i]P$，则

$$
\psi_{\sum_i c_i v_i}(P)=W(v)
\prod_i\psi_{c_i}(P)^{e_i(v)}
\prod_{i<j}\psi_{c_i+c_j}(P)^{e_{ij}(v)} .
\tag{1}
$$

3. 对非零整数向量 $v$，在通用曲线上有有理函数恒等式

$$
\Psi_{mv}=\psi_m(S_v)\Psi_v^{m^2},\qquad
\Psi_{v+\mathbf e_i}\Psi_{v-\mathbf e_i}
  =(x(T_i)-x(S_v))\Psi_v^2 .
\tag{2}
$$

后两条可以直接将复数上的 $\sigma$ 表达式相消得到。第二个等式还用到 $\sigma(z+w)\sigma(z-w)=(\wp(w)-\wp(z))\sigma(z)^2\sigma(w)^2$，见 [Stange 引理 3.5 与 4.2](https://arxiv.org/pdf/0710.1316)。从特征零特化时，网多项式在通用仿射坐标环逆转各横坐标差后正则。通用曲线的方程对每个 $y_i$ 首一，该环无整数挠元。等式先在通用曲线上清分母，再在正则处特化，因而小特征也适用。(1) 中可能有负幂的底数都非零，故 $\sum_i c_i v_i$ 为零或被 $r$ 整除时 (1) 仍可使用。(2) 右侧在 $S_v=O$ 时的处理见第 3 节。

## 2. 完美周期归一化

写 $\ell=q-1$，$L=\ell+r$，取整数 $\eta$ 满足 $r^2\eta\equiv 1\bmod \ell$。设

$$
\phi(O)=0,\qquad
\phi(T)=\left(\frac{\psi_\ell(T)}{\psi_L(T)}\right)^{\eta}
\quad(T\in G\setminus\{O\}).
\tag{3}
$$

因 $r\nmid\ell$，分子分母都非零，故 $\phi(T)\ne0$。当 $q=2$ 时非零元素只有 $1$，可直接取 $\eta=1$。对所有 $n\in\mathbb Z$ 有

$$
\boxed{\phi([n]P)=\phi(P)^{n^2}\psi_n(P).}
\tag{4}
$$

先设 $r\nmid n$。对 $a=\ell,L$ 分别使用复合公式

$$
\psi_a([n]P)\psi_n(P)^{a^2}
=\psi_{an}(P)=\psi_n([a]P)\psi_a(P)^{n^2}.
$$

因 $[\ell]P=[L]P$，两式相除给出

$$
\frac{\psi_\ell([n]P)}{\psi_L([n]P)}
=\left(\frac{\psi_\ell(P)}{\psi_L(P)}\right)^{n^2}
   \psi_n(P)^{L^2-\ell^2}.
$$

取 $\eta$ 次幂，利用 $L^2-\ell^2\equiv r^2\bmod\ell$ 得 (4)。若 $r\mid n$，两侧都为零。换用 $G$ 中任何其他非零点作生成元，证明相同。特别地 $\phi(-T)=-\phi(T)$，且 $n\mapsto\phi([n]P)$ 以 $r$ 为最小正周期，因为其零集恰为 $r\mathbb Z$。

**勘误。** [Lauter 与 Stange，arXiv:0803.0728v2，定理 6](https://arxiv.org/pdf/0803.0728v2) 的式 (3) 给出这里的 $\phi$。其式 (4) 印作指数 $n^2-1$，代入 $n=1$ 会要求 $\phi(P)=1$。上面的推导和该定理后半的多元公式给出指数 $n^2$。指数 $n^2-1$ 用于下文的商 $\phi([n]P)/\phi(P)$。

令

$$
A_v=\prod_i\phi(T_i)^{e_i(v)}
            \prod_{i<j}\phi(T_i+T_j)^{e_{ij}(v)}\in\mathbb F_q^\times .
$$

则整个群上的归一化网满足

$$
\boxed{\phi(S_v)=A_v W(v).}
\tag{5}
$$

为证明它，任选满足 $T_i=[c_i]P$ 的整数 $c_i$。将 (4) 代入 $A_v$ 并使用 (1)，剩下的 $\phi(P)$ 的总指数为

$$
\sum_i c_i^2 e_i(v)+\sum_{i<j}(c_i+c_j)^2 e_{ij}(v)
=\left(\sum_i c_i v_i\right)^2 .
$$

再用一次 (4) 即得 (5)，包括 $S_v=O$ 与 $v=0$。证明中选择的 $c_i$ 无需计算。(3) 只作用于已知点。相应的除法多项式可用倍增递推求值，所需域运算次数为 $O(\log(q+r))$。具体地，给定 $\psi_0,\ldots,\psi_4$ 的标准初值，递推为

$$
\begin{aligned}
\psi_{2k+1}&=\psi_{k+2}\psi_k^3-\psi_{k-1}\psi_{k+1}^3,\\
\psi_{2k}&=\frac{\psi_k}{\psi_2}
       (\psi_{k+2}\psi_{k-1}^2-\psi_{k-2}\psi_{k+1}^2).
\end{aligned}
$$

初值见 [Stange 命题 3.8](https://arxiv.org/pdf/0710.1316)。递推由一元网恒等式给出，求值处的 $\psi_2$ 非零。从 $k$ 附近半径 $4$ 的连续窗口可产生 $2k$ 或 $2k+1$ 附近同样半径的窗口，故能按二进制位推进。

## 3. 奇数倍的正则化网商

对正整数 $b$ 定义

$$
K_b(U)=
\begin{cases}
\phi([b]U)/\phi(U),& U\ne O,\\
b\cdot 1_{\mathbb F_q},& U=O.
\end{cases}
$$

对 $r\nmid b$ 有 $K_{ab}(U)=K_a([b]U)K_b(U)$。在 $U\ne O$ 处可消去非零的 $\phi([b]U)$，在 $U=O$ 处则由定义得到。

下面 $b$ 为奇数。令 $D_b=(b^2-1)/2$。奇数除法多项式只含 $x$，写作

$$
\psi_b=\sum_{k=0}^{D_b}\beta_{b,k}x^k,\qquad
\beta_{b,D_b}=b,\qquad
F_b(X,Z)=\sum_{k=0}^{D_b}\beta_{b,k}X^kZ^{D_b-k}.
$$

为核对最高次系数，可先在通用特征零曲线上用 $\psi_b=\sigma(bz)/\sigma(z)^{b^2}$。奇数 $b$ 时它为偶函数，唯一可能极点在 $O$，所以是 $x$ 的多项式。由 $\sigma(z)=z+O(z^5)$ 及 $x=z^{-2}+O(1)$ 得上述次数和最高次系数。一元的通用整性使多项式系数可在长 Weierstrass 模型上整系数特化。确切地说，通用坐标环在 $x$ 的多项式环上有基 $1,y$，特征零下 $y$ 的系数为零，因此整环中的该系数也为零。若 $p\mid b$，特化后最高次项允许消失，齐次化次数仍取 $D_b$。

固定任一基点 $T_j$，令

$$
X_v=x(T_j)W(v)^2-W(v+\mathbf e_j)W(v-\mathbf e_j),
\qquad R_b(v)=F_b(X_v,W(v)^2).
$$

对所有 $v$ 有

$$
\boxed{K_b(S_v)=A_v^{\,b^2-1} R_b(v).}
\tag{6}
$$

当 $S_v\ne O$ 时，(2) 给 $X_v=x(S_v)W(v)^2$，于是
$R_b(v)=\psi_b(S_v)W(v)^{b^2-1}$。用 (4) 和 (5) 得 (6)。

当 $S_v=O$ 时，利用 $e_i,e_{ij}$ 的二次性与 $A_{\mathbf e_j}=\phi(T_j)$，得到

$$
A_{v+\mathbf e_j}A_{v-\mathbf e_j}=A_v^2\phi(T_j)^2.
$$

配合 (5) 和奇性，

$$
A_v^2X_v
=-\frac{\phi(T_j)\phi(-T_j)}{\phi(T_j)^2}=1 .
$$

因此 (6) 的右侧为 $F_b(1,0)=b$。这里也包括 $v=0$，此时 $W(0)=0$，$X_0=1$，$R_b(0)=b$。若 $b=1$，取 $F_1=1$。

在通用曲线上，非零向量 $v$ 给出 $R_b(v)=\Psi_{bv}/\Psi_v$ 的有理函数恒等式，由 (2) 即得。只在各 $x(T_i)-x(T_j)$ 可逆的仿射开集上讨论时，左侧给出右侧的正则延拓。特化和清分母均可用 $F_b$ 的公式，不用在某个网值为零的输入上作除法。$v=0$ 时使用 $R_b(0)=b$，不能将其视作两个恒零有理函数的商。这里的 $R_b(v)$ 与 $A_v$ 分别对应[倍乘商与高度估计](net-quotient.md)中的 $C_{b,v}$ 与 $J(v)$。

## 4. 行列式恒等式与零点指示函数

记

$$
V(U)=\begin{pmatrix}
\phi(U+P)^2\\
\phi(U+2P)\phi(U)
\end{pmatrix}.
$$

对任意 $U,U'\in G$，有

$$
\det(V(U),V(U'))
=-\phi(P)^2\phi(U-U')\phi(U+U'+2P).
\tag{7}
$$

证明只需一元椭圆网的三项恒等式

$$
\phi(X+Y)\phi(X-Y)\phi(Z)^2
+\phi(Y+Z)\phi(Y-Z)\phi(X)^2
+\phi(Z+X)\phi(Z-X)\phi(Y)^2=0 .
$$

将 $X,Y,Z$ 写成 $P$ 的整数倍，由 (4) 可提取三个相同的二次幂因子，剩下正是 [Stange 定理 3.7 与 4.6](https://arxiv.org/pdf/0710.1316) 中令第四个指标为零的网恒等式。取 $X=U+P,\ Y=U'+P,\ Z=P$ 即得 (7)。这一步没有除以可能消失的因子。

将 $r$ 按基数 $B$ 展开成 $d$ 位。每个非零奇数位 $c$ 保留为一个增量系数，每个非零偶数位 $c$ 拆为 $c-1$ 和 $1$。按位从低至高排列，得到

$$
r=\sum_{t=1}^M s_t,\qquad s_t=b_t B^{h_t},\qquad
1\le M\le 2d,\quad 0\le h_t<d,\quad
1\le b_t<B,\quad b_t\text{ 为奇数}.
$$

记 $a_0=0,\ a_t=\sum_{\nu=1}^t s_\nu$。定义

$$
\begin{aligned}
J_t(U)&=
\phi([a_{t-1}+a_t]U+2P)
\prod_{\substack{0\le j\le M\\j\notin\{t-1,t\}}}
       \phi([a_j]U+P)^2,\\
L_t(U)&=K_{b_t}([B^{h_t}]U)
               \prod_{h=0}^{h_t-1}K_B([B^h]U),\\
\kappa&=r\,\phi(2P)\phi(P)^{2M-2}.
\end{aligned}
$$

空积为 $1$。因 $r\nmid B$，第 3 节给出 $L_t=K_{s_t}$。又因 $r\ne p$ 且 $P,2P\ne O$，故 $\kappa\ne0$。

**零点公式。** 对 $U\in G$，有

$$
\boxed{\sum_{t=1}^M J_t(U)L_t(U)=\kappa\,\mathbf 1_{U=O}.}
\tag{8}
$$

令 $V_j=V([a_j]U)$，用 $w_j$ 表示其第一坐标。展开行列式后中间项两两抵消，得到多项式恒等式

$$
\sum_{t=1}^M\det(V_t,V_{t-1})
\prod_{\substack{0\le j\le M\\j\notin\{t-1,t\}}}w_j
=\det(V_M,V_0)\prod_{j=1}^{M-1}w_j .
$$

由于 $[r]U=O$，右侧为零。由 (7)，左侧是
$-\phi(P)^2\sum_t J_t(U)\phi([s_t]U)$。当 $U\ne O$，除以 $-\phi(P)^2\phi(U)$ 即得 (8)。即使某个 $w_j=0$，该推导也成立。当 $U=O$，每项的 $J_t(O)$ 都是 $\phi(2P)\phi(P)^{2M-2}$，而 $\sum_t L_t(O)=\sum_t s_t=r$，故仍有 (8)。

## 5. 固定基点列与参数界

设 $u=\sum_{i=0}^{d-1} z_i B^i$，$0\le z_i<B$，且 $U=[u]P-Q$。取共同的候选基点列

$$
P_\nu=[B^\nu]P\quad(0\le\nu\le2d-2),\qquad
Q_j=[B^j]Q\quad(0\le j<d).
$$

删除 $O$。在每个 $\{T,-T\}$ 等价类中保留一个代表，把原列中的系数按相同点相加、相反点相减。这样所有因子共用同一列 $\mathbf T$，点数 $1\le s\le 3d-1$。合并是固定整数线性映射，不增加系数向量的一范数。应先合并再定义 $A_v,W(v)$，避免在原始重复点处求网函数值。

对 $c=\sum_{j=0}^{d-1}\gamma_j B^j$ 有

$$
[c]U+[k]P
=\sum_{\nu=0}^{2d-2}
\left[k\,\mathbf 1_{\nu=0}+\sum_{i+j=\nu}\gamma_j z_i\right] P_\nu
-\sum_{j=0}^{d-1}[\gamma_j]Q_j .
\tag{9}
$$

对 $J_t$ 中的 $c=a_j$ 或 $a_{t-1}+a_t$ 可取未进位系数 $0\le\gamma_j\le2(B-1)$，$k=1,2$。对 $L_t$ 中的 $c=B^h$ 仅有一个非零系数 $1$，且 $k=0$。所以所有网指标 $v$ 均为数字 $z_i$ 的整系数仿射式。设

$$
H_K=1+d(B-1),\qquad H_J=2+2d(B-1)H_K.
$$

由 (9) 得 $L_t$ 所用 $v$ 满足 $\|v\|_1\le H_K$，$J_t$ 所用 $v$ 满足 $\|v\|_1\le H_J$。齐次化公式额外用到的 $v\pm\mathbf e_j$ 至多再增加 $1$。商的分子指标 $bv$ 的一范数至多 $BH_K$。

用 (5) 和 (6) 替换 $J_t,L_t$ 的每个因子。计入重数，$J_t$ 含 $2M-1\le4d-1$ 个普通网值，$L_t$ 含 $h_t+1\le d$ 个奇数倍正则化网商。其余因子全是至多 $s(s+1)/2$ 个已知非零域元素的整数二次幂积。由于

$$
\sum_i|e_i(v)|+\sum_{i<j}|e_{ij}(v)|
\le\tfrac32\|v\|_1^2 ,
$$

可把各底数的指数绝对值上界相加，得到每项的统一上界

$$
\tfrac32\bigl((4d-1)H_J^2+dB^2H_K^2\bigr)=O(d^5 B^4).
$$

具体地，先对 (9) 各坐标用系数绝对值和各数字上界作逐坐标估计，再把这些估计代入 $|e_i|,|e_{ij}|$ 的三角不等式。所得逐底数上界之和仍满足上述估计。这允许对固定底数的负指数做统一平移。

最后，把 $0\le u<H$ 按与 $H$ 首次不同的最高位划分成至多 $d$ 个不相交整数盒。这里 $r$ 为素数且 $B<r$，所以 $r<B^d$。对每个盒、每个 $t$ 求和，再除以 $\kappa$。由 (8) 得到 $C(H)\cdot 1_{\mathbb F_q}$。由于 $u\mapsto[u]P$ 在 $[0,r)$ 单射，$C(H)$ 只能为 $0$ 或 $1$，在任何特征下都能精确读出。二分 $H$ 便可确定唯一解。对 $Q=O$ 也可直接返回 $0$。

例如取 $n=\lceil\log_2 q\rceil+2$，$h=\lceil\sqrt{n\log_2 n}\rceil$，$B=2^h+1$。若 $B\ge r$ 可在 $O(B)$ 次群运算内直接枚举。否则 $d=O(\sqrt{n/\log n})$，上述指标上界与二次幂指数上界均为 $L_q[1/2,O(1)]$。从这些大小界到总时间界还需要联合求和的代价估计，特别是不能把 $B$ 的多项式代价独立相乘 $d$ 次。

## 6. 一个特征整除基数的例子

在 $\mathbb F_3$ 上取 $E$ 为 $y^2+xy=x^3+2x^2+2x+1$，$P=(0,1)$。逐个代入 $x=0,1,2$ 各得到两个仿射点，加上 $O$ 后群阶为 $7$。取 $B=3$，则 $7=1+3+3$，取 $a_j=0,1,4,7$。由 (3) 或除法多项式递推可得

$$
(\phi([i]P))_{i=0}^6=(0,2,2,1,2,1,1),\qquad \kappa=2.
$$

各项均按模 $3$ 计算。

| $i$ | $J_1L_1([i]P)$ | $J_2L_2([i]P)$ | $J_3L_3([i]P)$ | 和 |
|---:|---:|---:|---:|---:|
| 0 | 2 | 0 | 0 | 2 |
| 1 | 1 | 0 | 2 | 0 |
| 2 | 2 | 2 | 2 | 0 |
| 3 | 1 | 2 | 0 | 0 |
| 4 | 1 | 1 | 1 | 0 |
| 5 | 0 | 2 | 1 | 0 |
| 6 | 2 | 1 | 0 | 0 |

第一行的后两项都含 $K_3(O)=0$。在 $i=6$ 时 $w_1=\phi([7]P)^2=0$，行列式恒等式仍能使用。这个例子也直接检验 (4) 的勘误，因为 $\phi(P)=2\ne1$。
