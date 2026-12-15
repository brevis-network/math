# 一族普通二元椭圆曲线上的 $L[1/2]$ 期望时间界

这份笔记给出一个特殊族的数学论证。关键在于用一条低次曲线同时表示所有共轭点，再直接求解原椭圆曲线群中的点分解。即使求和映射不可分，也能给出可分解目标所占比例的下界。适用性来自系数的 Frobenius 轨道满足的线性关系。此处的点分解方法仅适用于所述的特殊族。主稿对一般曲线另用椭圆网。

## 1. 命题与参数

设 $d\ge 7$ 是奇数，$q=2^s$，$k=\mathbb F_q$，$K=\mathbb F_{q^d}$，$Q=q^d$。下文用 $Q$ 表示域大小，用 $P,R$ 表示离散对数输入。记

$$
 L_Q[1/2,c]=\exp\!\big((c+o(1))\sqrt{\ln Q\,\ln\ln Q}\big).
$$

**命题。** 给定 $a\in k$、$u,v\in K^\times$，考虑普通椭圆曲线

$$
 E\colon y^2+xy=x^3+a x^2+(uv)^2.
$$

令 $u_i=u^{q^i},\ v_i=v^{q^i},\ e_i=(u_i,v_i)$，其中 $0\le i<d$。假设

$$
\begin{gathered}
 \operatorname{Tr}_{K/k}u\ne 0,\qquad
 e_0,\ldots,e_{d-1}\ \text{两两不同},\\
 r=\dim_{\mathbb F_2}\langle e_i:0\le i<d\rangle,\qquad
 L=2^r\le d^3,\qquad q\ge d^{32d}.
\end{gathered}
\tag{1}
$$

给定 $P,R\in E(K)$ 且承诺 $R\in\langle P\rangle$，存在经典 Las Vegas 算法，返回满足 $[x]P=R$ 的整数 $x$，期望位时间

$$
 q^{O(1)}d^{O(d)}\operatorname{poly}(\log Q).
\tag{2}
$$

这里采用标准有限域表示，域运算、在 $\mathbb F_2$ 上取坐标及 Frobenius 运算都可在 $\operatorname{poly}(\log Q)$ 位时间内完成。给定基点阶时可返回最小非负代表。算法容许任意余因子，不要求群阶分解、GRH、随机矩阵满秩或平滑性假设。若给出的曲线只含常数项 $(uv)^2$，命题要求另给满足 (1) 的分解。第 7 节的显式族固定 $u=1$，可直接取唯一的平方根求 $v$。

若另有 $s=O(d\log d)$，则 (1) 给出 $\ln Q=\Theta(d^2\log d)$，从而 (2) 为 **$L_Q[1/2,O(1)]$**。这对有大素数阶子群的输入同样成立。文中没有证明该族存在无限多个素因子达到 $Q^{\Omega(1)}$ 的群阶。若按子群阶 $\ell$ 而非 $Q$ 衡量，需要 $\log\ell=\Theta(\log Q)$ 才能直接改写成 $L_\ell[1/2,O(1)]$。

## 2. 因子基及其在同一条曲线上的表示

令 $b=uv$，在 $x\ne0$ 上作代换

$$
 x=uz,\qquad y=xw+b,\qquad w^2+w=uz+a+v/z.
\tag{3}
$$

取因子基 $\mathcal B$ 为满足 (3) 且 $z\in k^\times,\ w\in K$ 的全部点。这种 Artin–Schreier 表示及系数分解见 [Heß 第 5、6 节](https://doi.org/10.1112/S146115700000108X)，取 $u=1$ 时还可对照 [Gaudry、Heß、Smart 第 3 节](https://www.kantmath.de/publications/papers/weil_descent.pdf)。

设 $U=\operatorname{Tr}_{K/k}u$，$V=\operatorname{Tr}_{K/k}v$。由 $d$ 为奇数，$K$ 中 (3) 的解数等于 $k$ 中 $t^2+t=Uz+a+V/z$ 的解数，均由右端的绝对迹决定。若 $V=0$，因 $U\ne0$，得到 $q$ 或 $q-2$ 个点。若 $V\ne0$，用 (3) 的逆变换得到系数为 $a,(UV)^2$ 的 $k$ 上椭圆曲线，扣除无穷点及横坐标为零的点后，Hasse 界给出至少 $q-1-2\sqrt q$ 个点。因此

$$
 q/2\le |\mathcal B|\le 2q.
\tag{4}
$$

枚举 $k^\times$ 并在 $\mathbb F_2$ 上解线性方程即可列出 $\mathcal B$。子域 $k$ 本身可作为 $t^q=t$ 的解空间求得。

从 $e_i$ 中选取基 $e_{i_1},\ldots,e_{i_r}$，写 $e_i=\sum_j h_{ij}e_{i_j}$，其中 $h_{ij}\in\mathbb F_2$。任一关系 $\sum_i\eta_i e_i=0$ 满足 $\sum_i\eta_i=0$，因为对第一坐标取 $K/k$ 的迹得到 $U\sum_i\eta_i=0$。特别地，每行 $h_i$ 的系数和为 $1$。

在 $z\ne0$ 上定义曲线 $C$

$$
 Z_j^2+Z_j=u_{i_j}z+a+v_{i_j}/z,\qquad 1\le j\le r.
\tag{5}
$$

任意非空的右端 $\mathbb F_2$ 线性组合在 $0$ 或 $\infty$ 有一阶极点，因而不可能等于 $\overline K(z)$ 中的 $f^2+f$。这证明 (5) 在代数闭包上给出次数 $L$ 的域扩张。具体而言，分裂域的自同构通过 $Z_j\mapsto Z_j+\epsilon_j$ 嵌入 $\mathbb F_2^r$。若像是真子空间，则存在非零线性组合被整个群固定，与极点论证矛盾。方程对各 $Z_j$ 首一且导数为 $1$，故在 $z\ne0$ 上给出几何不可约的光滑曲线。

写 $Z(i)=\sum_j h_{ij} Z_j$，$E_i=E^{(q^i)}$。由行和为 $1$，有映射

$$
 \phi_i\colon C\longrightarrow E_i,\qquad
 (z,\mathbf Z)\longmapsto (u_i z,\ u_i z Z(i)+u_i v_i).
\tag{6}
$$

**因子基的单射。** 给定 $\mathcal B$ 中由 $(z,w)$ 表示的点，置 $Z_j=w^{q^{i_j}}$。对于每个关系 $\sum_i\eta_i e_i=0$，量 $S=\sum_i\eta_i w^{q^i}$ 满足 $S^2+S=0$，故 $S\in\mathbb F_2$。取迹得到

$$
 S=\operatorname{Tr}_{K/k} S
   =\Big(\sum_i\eta_i\Big)\operatorname{Tr}_{K/k}w=0 .
$$

这里第一步用到 $d$ 为奇数。于是 $Z(i)=w^{q^i}$，所有 $\phi_i$ 同时给出该点的共轭。特别地，$\phi_0\circ\iota$ 是因子基上的恒等映射，其中 $\iota$ 就是上述构造，故有单射 $\iota\colon\mathcal B\hookrightarrow C(K)$。后面仅在这个已知子集上计数。

## 3. 支配性与可控次数

令 $A=\prod_{i=0}^{d-1}E_i$，$\phi=(\phi_i)_i$。以下几何论证均在代数闭包上进行。平移 $g\in\mathbb F_2^r$ 对第 $i$ 个分量的作用是椭圆曲线群中的符号 $\chi_i(g)=(-1)^{h_i\cdot g}$。这些整数值特征标非平凡且两两不同。由正交性，

$$
 \sum_g [\chi_i(g)]\,\phi(g\cdot W)
 =(O,\ldots,O,[L]\phi_i(W),O,\ldots,O).
\tag{7}
$$

若 $\phi(C)$ 落在某闭子群的平移内，左端因 $\sum_g\chi_i(g)=0$ 落在该子群内。每个 $\phi_i$ 非恒定，乘 $L$ 的映射即便不可分仍是满射，因此该子群含有每一条坐标轴，只能是 $A$。

令 $S_t$ 为 $t$ 次求和的像的闭包。各 $S_t$ 不可约。若 $\dim S_{t+1}=\dim S_t$，则对所有 $W\in C$ 都有 $S_t+\phi(W)=S_{t+1}$。于是 $S_t$ 的闭稳定子群包含每个 $\phi(W)-\phi(W')$，由上段必为 $A$。因此到达 $A$ 前维数逐步增长，$S_d=A$。再逐分量取横坐标可知下列有理映射支配

$$
 f\colon C^d\dashrightarrow\mathbb A^d,\qquad
 f_i(W_1,\ldots,W_d)=x\Big(\sum_{j=1}^d\phi_i(W_j)\Big).
\tag{8}
$$

这一步没有用雅可比矩阵满秩。事实上 (6) 对不变微分 $dx/x$ 的拉回全是 $dz/z$，切空间判据在这里会遗漏不可分情形。

**平面模型。** 取 $\mathbb F_2$ 线性无关的 $c_1,\ldots,c_r\in K$，置 $T=\sum_j c_j Z_j$。记 (5) 的右端为 $A_j(z)$，则

$$
 T^{2^h}=\sum_j c_j^{2^h}
 \left(Z_j+\sum_{\nu=0}^{h-1}A_j(z)^{2^\nu}\right).
\tag{9}
$$

取 $0\le h<r$，此时 $Z_j$ 的系数构成的 Moore 矩阵 $(c_j^{2^h})_{h,j}$ 可逆。若存在行关系，就会有次数不超过 $2^{r-1}$ 的非零线性化多项式在 $\langle c_j\rangle_{\mathbb F_2}$ 的 $2^r$ 个点上消失。解出所有 $Z_j$ 后取 $h=r$，得到

$$
 T^L=G(z,T),\quad \deg_T G<L.
\tag{10}
$$

右端是 $T$ 的线性化多项式加 $z$ 指数绝对值至多 $L/2$ 的 Laurent 多项式。因 $T$ 在平移群下有 $L$ 个共轭，这正是最小多项式。清分母并去掉 $z$ 因子得到几何不可约平面曲线，方程记 $F(z,T)=0$，总次数 $\Delta\le 2L$。在 $z\ne0$ 上 (9) 给出正则逆映射，无须在清分母后加入 $z=0$ 上的点。

**加法次数。** 用共同分母的三元组 $(X,Y,D)$ 表示 $(X/D,Y/D)$。叶节点 (6) 可取分母 $z^L$，总次数至多 $3L$。若两个子节点次数至多 $D_0$，置

$$
\begin{aligned}
 A'&=X_1D_2+X_2D_1,& B'&=Y_1D_2+Y_2D_1,& W'&=D_1D_2,\\
 J&=((B')^2+A'B'+a(A')^2)W'+(A')^3,&
 M&=(A')^2 W'.
\end{aligned}
$$

当 $A'D_1D_2\ne0$ 时横坐标为 $J/M$，和点可表示为

$$
 (A'D_1J,\ B'(X_1M+D_1J)+A'D_1J+A'Y_1M,\ A'D_1M).
$$

各项次数至多 $9D_0$。在平衡二叉树上合并 $d$ 个点，深度至多 $\lceil\log_2 d\rceil$，故每个 $f_i=N_i/D_i$ 的分子分母次数至多 $3L\cdot 9^{\lceil\log_2 d\rceil}\le d^9$。每次合并的两个子和来自不相交的变量组，且各自支配 $E_i$，所以它们横坐标相等是一个真闭条件。令 $H=\prod_i D_i$，则 $H$ 在 $C^d$ 上非零且次数至多 $d^{10}$。由分母递推，$H\ne0$ 保证所有叶节点和中间节点的公式均有效。

## 4. 定量排除正维纤维

令 $w_1,\ldots,w_{2d}$ 依次表示各平面坐标 $z_j,T_j$。取 $B_0=d^{22d}$。对每个 $w_h$，存在非零多项式

$$
 G_h(Y_1,\ldots,Y_d,Z),\qquad
 \deg G_h\le B_0,\qquad G_h(f,w_h)=0.
\tag{11}
$$

为核对次数，将 $d+1$ 个变量总次数至多 $B_0$ 的单项式代入 $(f,w_h)$，乘 $H^{B_0}$ 清除分母。所得式子的总次数至多 $B_0 d^{11}$。用 (10) 逐个降低各 $T_j$ 的次数，每步将对应的 $z_j$ 指数最多改变 $L$，故最终 $T_j$ 次数小于 $L$，每个 $z_j$ 指数绝对值至多 $2B_0d^{14}$。这些式子的张成空间维数至多

$$
 \big[L(4B_0d^{14}+1)\big]^d
 \le (B_0d^{18})^d
 < B_0^{d+1}/(d+1)! .
$$

右端不超过原单项式数，给出 (11)。由 (8) 的支配性，$Y$ 的非零多项式代入 $f$ 后仍非零。每个 $G_h$ 作为 $Z$ 的多项式选取一个非零系数 $g_h(Y)$，得到

$$
 J_* =H\prod_{h=1}^{2d}\big(H^{B_0}g_h(f)\big).
$$

这是 $C^d$ 上非零的多项式，总次数至多 $B_0d^{12}$。若一个元组上 $J_*\ne0$，则它的 $f$ 值在开集 $H\ne0$ 内只有有限个原像，因为每个坐标均满足一个非零的一元方程。这里只证明 $J_*$ 存在，算法不需要计算它。

**网格计数。** 对平面不可约曲线 $C$ 上任一大小为 $b_0$ 的有限点集 $\mathcal S$，若总次数 $D$ 的多项式在 $C^d$ 上不恒为零，它在 $\mathcal S^d$ 的零点至多 $d\Delta D b_0^{d-1}$。当 $d=1$ 时为平面 Bézout 定理。归纳时，选最后一个曲线变量的一个几何点，使相应专化在前 $d-1$ 个曲线变量上非零。令最后一个变量自由时恒为零的坏前缀必落在这个专化的零集中。其余每个前缀最多贡献 $\Delta D$ 个零点，由归纳即得。

应用于 $\mathcal S=\iota(\mathcal B)$ 及 $J_*$。由 $d\Delta B_0 d^{12}\le d^{26d}$、(1) 和 (4)，至少一半元组满足 $J_*\ne0$。对给定 $Y\in K^d$，考虑 $2d+1$ 个变量的方程

$$
 F(z_j,T_j)=0\ (1\le j\le d),\qquad
 N_i-Y_{i+1}D_i=0\ (0\le i<d),\qquad
 \lambda H-1=0.
\tag{12}
$$

每个方程总次数小于 $d^{12}$。良好元组对应的 (12) 只有有限个几何解，故按 Bézout 定理其个数至多 $(d^{12})^{2d+1}\le d^{26d}$。变量 $\lambda$ 的值唯一，且排除了所有不适用加法公式的点。

对椭圆曲线目标 $S\ne O$，在 (12) 中代入 $Y_{i+1}=x(S)^{q^i}$。列出包含全部孤立 $K$ 解的候选集，筛选每个分量是否属于 $\iota(\mathcal B)$，并检查原群中的和是否为 $S$。成员测试只需检查 $z^q=z$，用 (9) 恢复各 $Z_j$，再核对 $Z_j=Z(0)^{q^{i_j}}$，无需遍历因子基。对 $O$ 可直接报告本次分解失败。每个良好元组的原群和都是仿射点，且由 (6) 及其共轭性质，该元组必在相应候选集中。故均匀 $S\in E(K)$ 的分解成功概率至少

$$
 \frac{|\mathcal B|^d/2}{d^{26d}\#E(K)}
 \ \ge\ \frac{2^{-d-2}}{d^{26d}}
 \ \ge\ \frac{1}{q}.
\tag{13}
$$

这里用到 $\#E(K)\le 2q^d$。证明不需要计算 $J_*$，也不要求分解唯一。横坐标遗失的符号信息由最后的群等式检查恢复。

## 5. 孤立根的位复杂度

下面给出 (12) 所需的求解引理。它也适用于含有正维分支或重根的例外目标。

**引理。** 在特征二有限域 $K$ 上，给定 $k_0$ 个变量的 $k_0$ 个次数小于 $D$ 的多项式 $F_i$，其中 $D\ge2$，可在 $D^{O(k_0)}\operatorname{poly}(\log |K|)$ 确定性位时间内产生一个列表，包括所有几何孤立的 $K$ 解。允许额外列出其他 $K$ 解。

**证明。** 引入形式参数 $t$，考虑

$$
 t X_i^D-F_i=0,\quad 1\le i\le k_0.
$$

在 $K(t)$ 上按总次数优先的单项式序，首项两两互素，因此这些式子构成 Gröbner 基。商代数的标准单项式为各指数小于 $D$ 的单项式，共 $N=D^{k_0}$ 个。计算乘以 $\ell_c=\sum_{i=1}^{k_0} c^{i-1}X_i$ 的矩阵，$c$ 也是形式变量。以 $X_i^D=t^{-1}F_i$ 约化，每步总次数至少降低一。只需处理次数至多 $k_0D$ 的单项式，个数为 $\binom{k_0D+k_0}{k_0}=D^{O(k_0)}$。按次数递推保存约化结果即可避免反复展开。矩阵元对 $t^{-1}$ 的次数至多 $k_0D$，对 $c$ 的次数小于 $k_0$。

记该矩阵的特征多项式为 $A(t,c,U)$。将其乘以最小的 $t^e$ 去掉 $t$ 的负幂，令 $A_0(c,U)=(t^e A)|_{t=0}$，则 $A_0\ne0$。可用无除法特征多项式算法，涉及固定三个形式变量 $t^{-1},c,U$，次数均为 $N,k_0,D$ 的多项式，故仍在引理的时间界内。

设 $\alpha$ 是原方程的几何孤立根。变形方程在 $k_0+1$ 维仿射空间内由 $k_0$ 个方程定义，经过 $(0,\alpha)$ 的不可约分支依维数定理至少一维。由于 $\alpha$ 孤立，该分支不含于 $t=0$，故其在 $t$ 轴上的像稠密。在分支的函数域中，Cayley–Hamilton 恒等式给出 $A(t,c,\ell_c(X))=0$。乘 $t^e$ 后沿分支专化，得到

$$
 A_0(c,\ell_c(\alpha))=0
$$

作为 $c$ 的恒等式。因此只需列出 $A_0(c,U)$ 的所有次数小于 $k_0$ 的 $K[c]$ 根。

用 [Roth 与 Ruckenstein 的逐系数求根方法](https://www.site.uottawa.ca/~zhcheng/efficient.pdf)。先除尽公共因子 $c$，对剩余式 $B(c,U)$ 的专化 $B(0,U)$ 的每个 $K$ 根 $\gamma$，代入 $U=\gamma+cV$，再除尽公共因子 $c$，继续 $k_0$ 层。若 $\gamma$ 的重数为 $m$，展开中 $c^mV^m$ 的系数非零，且 $V^j$ 的系数被 $c^j$ 整除。故子节点的专化次数至多 $m$，每层分支总数至多 $N$。到达叶节点后代回原系统检查。

求专化的 $K$ 根时，先与 $U^{|K|}-U$ 取最大公因式，再用 $\operatorname{Tr}_{K/\mathbb F_2}(\beta U)$ 逐个分裂，$\beta$ 遍历一组绝对基。迹配对非退化，能区分任何两个不同的 $K$ 根。通过模多项式反复平方计算各个迹，位时间为次数与 $\log |K|$ 的多项式。引理得证。

取 $k_0=2d+1,D=d^{12}$，每次分解的位时间为 $d^{O(d)}\operatorname{poly}(\log Q)$。构造 (12) 时的稠密多项式表示也符合这一界。关于以孤立根为目标的点分解方法，可对照 [Diem 第二篇论文第 3 节，尤其是引理 3.4](https://msp.org/ant/2013/7-6/ant-v7-n6-p01-s.pdf)。

## 6. 从分解到离散对数

式 (13) 只对全群均匀目标成立。为覆盖任意子群，下面在每批关系中加入同一个随机平移点并将其作为额外未知列。令 $M_0\ge2$ 是 $\operatorname{ord}(P)$ 的一个已知倍数，位长 $O(\log Q)$。可用基点阶，或取群阶 $\#E(K)$，后者可由有限域上的多项式时间点计数得到，参见 [Pila 的统一点计数结果](https://arxiv.org/abs/math/0504570)。$P=O$ 时按承诺直接输出 $0$。

1. 均匀选 $T_0\in E(K)$。可均匀取 $x\in K$ 和一位随机比特。若 $x=0$，两种比特分别表示 $(0,b)$ 和 $O$。若 $x\ne0$，用比特选择该横坐标的两个点之一，无点则重抽。Hasse 界保证期望抽样次数为常数。
2. 对该批的每次尝试，独立均匀取 $a_j,b_j\in\mathbb Z/M_0\mathbb Z$，对 $S_j=T_0+[a_j]P+[b_j]R$ 求分解。只根据 $S_j$ 选择一个通过检查的分解。取 $m_0=|\mathcal B|+2$，至多尝试 $4qm_0$ 次，保留前 $m_0$ 个成功行。数量不够则开始新批。
3. 成功行满足

   $$
   [a_j]P+[b_j]R=\sum_{B\in\mathcal B}[n_{jB}]B-T_0.
   $$

   以 $(n_{jB},-1)$ 为行构造整数矩阵。行数超过列数，所以有非零整数左核向量 $\lambda$。在有理数上消元、清分母并除去所有系数的最大公因数，使 $\gcd_j\lambda_j=1$。选取规则只能依赖矩阵。由子式的 Hadamard 界，可令各个系数的位长为 $O(m_0\log(m_0d))$，用整数无分数消元只需多项式位时间。类似的整数核提取见 [Akshima 等第 5 节](https://eprint.iacr.org/2026/3187)。
4. 令 $A_0'=\sum_j\lambda_j a_j,\ B_0'=\sum_j\lambda_j b_j$。若 $B_0'$ 在模 $M_0$ 下可逆，输出 $-A_0'(B_0')^{-1}\bmod M_0$ 并检查群等式。否则开始新批。由于核关系在整数上成立，消去的点可处于任何余因子分量。

**成功概率。** 设 $\rho(T_0)$ 为该平移陪集 $T_0+\langle P\rangle$ 内可成功分解的比例。由 (13)，$\mathbb E\rho\ge1/q$，故 $\Pr(\rho\ge1/(2q))\ge1/(2q)$。对这样的平移，收集 $m_0$ 行的期望尝试次数不超过 $2qm_0$，Markov 不等式给出批内成功率至少 $1/2$。

写 $R=[\xi]P$。变换 $(a_j,b_j)\mapsto(a_j+\xi b_j,b_j)$ 是模 $M_0$ 的双射，而 $S_j$ 仅依赖第一坐标和 $T_0$。条件于全部目标、成功行选择及整数核向量，保留的 $b_j$ 仍然独立均匀。因 $\lambda$ 本原，$B_0'$ 在模 $M_0$ 下均匀。因此

$$
 \Pr\big(\gcd(B_0',M_0)=1\big)
 =\frac{\varphi(M_0)}{M_0}\ge\frac{1}{1+\log_2 M_0}.
$$

最后一界可将不同素因子依次下界为 $2,3,\ldots,h+1$，再用 $h\le\log_2 M_0$。核关系给出 $[A_0'+\xi B_0']P=O$，故所求解对 $\operatorname{ord}(P)$ 正确，即使 $M_0$ 是严格倍数也成立。批次数期望为 $O(q\log M_0)$，每批包含 $O(q^2)$ 次分解及规模 $O(q)$ 的整数线性代数，证明 (2)。

## 7. 满足条件且 $j$ 不落入真子域的无限族

取 $m\ge3$，令 $d=2^m-1$，取 $s$ 为不小于 $32d\log_2 d$ 的最小 $2$ 的幂。因此 $s<64d\log_2 d$，$\gcd(s,d)=1$。在 $\mathbb F_{2^m}$ 中选本原元 $\theta$，令 $p_+,p_-$ 为 $\theta,\theta^{-1}$ 在 $\mathbb F_2$ 上的最小多项式。两者都为 $m$ 次且互异，因为 $0\le i<m$ 时 $2^i+1<2^m-1$。它们均整除 $X^d-1$。

令 $\sigma(\alpha)=\alpha^2$ 作用在 $\mathbb F_{2^d}$ 上。正规基定理给出 $\mathbb F_2[X]$ 模同构

$$
 \mathbb F_{2^d}\simeq\mathbb F_2[X]/(X^d-1),\qquad X\ \text{作用为}\ \sigma.
$$

取 $\beta$ 对应于 $(X^d-1)/(p_+p_-)$ 的剩余类，其最小湮灭多项式即 $p_+p_-$。因此 $\sigma$ 轨道长度为 $d$，张成维数 $2m$。又因 $p_+p_-$ 整除 $1+X+\cdots+X^{d-1}$，全部共轭之和为零。

取 $c\in k$ 的绝对次数为 $s$，设 $u=1,\ v=c\beta,\ a=0$。因 $s$ 与 $d$ 互素，$q$ 次 Frobenius 只置换 $\beta$ 的上述轨道。于是 $\operatorname{Tr}_{K/k}u=1$，$\sum_i v_i=0$，$\sum_i e_i=(1,0)$，故

$$
 r=2m+1,\qquad L=2(d+1)^2\le d^3,\qquad |\mathcal B|=q-2.
$$

若 $(c\beta)^{2^h}=c\beta$，则

$$
 \beta^{2^h}/\beta=c/c^{2^h}\in
 \mathbb F_{2^d}\cap\mathbb F_{2^s}=\mathbb F_2.
$$

两边非零，只能为 $1$，于是 $s\mid h,\ d\mid h$。故 $c\beta$ 及 $j(E)=(c\beta)^{-2}$ 的绝对次数均为 $sd$。该曲线不可能同构于真子域上的曲线。这个断言仅涉及同构类，不排除与某些子域曲线同源。若需生成这族参数，在两个子域中直接枚举 $c,\beta$ 并检查绝对次数及线性湮灭关系至多花费 $(2^s+2^d)\operatorname{poly}(\log Q)$ 位运算，也满足 (2)。

## 8. 与已有工作的关系及剩余问题

[Gaudry、Heß、Smart](https://www.kantmath.de/publications/papers/weil_descent.pdf) 和 [Heß](https://doi.org/10.1112/S146115700000108X) 研究了由这种 Artin–Schreier 复合扩张产生的覆盖和 Jacobian。覆盖与分解相结合也可见 [Joux 与 Vitse 第 2 节](https://www-fourier.univ-grenoble-alpes.fr/~viva/research/articles/CoverDecomp.pdf)。本文估计的是利用覆盖参数直接向 $\prod E_i$ 求和的次数、纤维及成功率，未以整个覆盖曲线的 Jacobian 阶作为复杂度参数。此处不主张文献优先权。

对于任意 $\mathbb F_{q^d}$ 上的曲线，[Diem 的定理 2](https://msp.org/ant/2013/7-6/ant-v7-n6-p01-s.pdf) 给出 $\exp O(\max\{\log q,d\sqrt{\log q},d^{3/2}\})$ 的期望时间。令 $n=d\log q$，其中前两项是 $n/d,\sqrt{nd}$，在 $d\asymp n^{1/3}$ 时平衡为 $n^{2/3}$。这是该上界的参数计算，不构成一般算法的下界。

本笔记用 (1) 将覆盖次数压在多项式范围内。对于 $r=\Theta(d)$，若同样使用 (10) 的平面模型，次数 $2^r$ 放入 $O(d)$ 个变量的求解界会产生 $\exp O(d^2)$ 的项，证明就失去了目标量级。素域还缺少这里用来同时限制因子基和产生 $d$ 个共轭方程的子域结构。这两个地方都没有由 GRH 获得替代论证。
