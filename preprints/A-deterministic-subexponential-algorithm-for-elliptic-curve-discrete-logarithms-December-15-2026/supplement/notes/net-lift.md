# 椭圆网的同时提升与二次指数和

## 1. 结论与适用范围

设 $q=p^m$，$\mathbb F_q=\mathbb F_p[T]/(f)$，其中 $f$ 首一不可约，次数为 $m$。允许任意特征。设 $E/\mathbb F_q$ 为光滑的长 Weierstrass 曲线

$$
y^2+(a_1x+a_3)y=x^3+a_2x^2+a_4x+a_6.
$$

固定仿射点 $P_i=(x_i,y_i)$，$1\le i\le d$。假设 $[2]P_i\ne O$，且 $x_i$ 两两不同。允许点之间有整数线性关系。写 $W(v)=\Psi_v(P_1,\ldots,P_d)$，约定 $W(0)=0$，取 $W(2e_i)=2y_i+a_1x_i+a_3$ 的符号。这里用的是 [Stange 的网多项式，定义 3.1、命题 3.8 与定理 4.6](https://arxiv.org/pdf/0710.1316)。当 $d=1$ 且点为三阶时，仍取通常的除法多项式值。

给定 $k$ 维有限整数盒 $\mathcal B$，考虑域上的和

$$
S=\sum_{z\in\mathcal B}
 \prod_{\alpha=1}^{t} W(v_\alpha(z))
 \prod_{j=1}^{s}c_j^{Q_j(z)}.
\tag{1}
$$

这里 $v_\alpha(z)=A_\alpha z+b_\alpha\in\mathbb Z^d$ 为整系数仿射映射，$c_j\in\mathbb F_q^\times$，$Q_j$ 为有理系数、在盒上取整数值的至多二次多项式。设已知整数上界

$$
\|v_\alpha(z)\|_1\le H,\qquad |Q_j(z)|\le J_j,\qquad
H\ge1,\qquad J=\sum_jJ_j.
$$

**命题。** 当 $t$ 固定时，计算 (1) 可以确定性地归约到同一盒上的一般有理二次指数和

$$
\mathcal T(F)=\sum_{z\in\mathcal B}\exp(2\pi i F(z)),\qquad
F\in\mathbb Q[z_1,\ldots,z_k],\quad \deg F\le2 .
\tag{2}
$$

若输入二进制总长度为 $b$，则调用次数与其余位运算量均为 $2^{O(d)}\operatorname{poly}(b,H,J)$。每次调用所需的系数位长和绝对精度位数为 $\operatorname{poly}(b+\log(2+H+J))$。此处 $H,J$ 在运算量中按**数值**计费。空盒直接返回零。第 5 节还给出 $t$ 可变时的联合像条件。

例如 $n=\lceil\log_2 q\rceil+2$，$b=\operatorname{poly}(n)$，$d,k=O(\sqrt{n/\log n})$，$H+J\le\exp(O(\sqrt{n\log n}))$。若 (2) 在这里的输入与精度下可于 $n^{O(k+1)}$ 位时间求出，则 (1) 的总位时间为 $L_q[1/2,O(1)]$。这一命题只处理形如 (1) 的和。网值的零点条件本身还不能给出同成本的零点计数。

## 2. 用合流行列式控制分母

先令 $v\ne0$。去掉零分量并保留原来的次序，写

$$
m_i=|v_i|,\quad \epsilon_i=\operatorname{sgn}v_i,\quad
K=\sum_i m_i,\quad h_i=\binom{m_i}{2},\quad
Z_i=2y_i+a_1x_i+a_3 .
$$

$Z_i\ne0$ 正是 $P_i\ne-P_i$。点 $\epsilon_iP_i$ 处的 $x-x_i$ 是局部参数。令 $\eta_i(u)$ 是把 $x=x_i+u$ 代入曲线方程后，常数项为 $y(\epsilon_iP_i)$ 的唯一形式幂级数解。取函数列

$$
f_0=1,\qquad f_{2a}=x^a\ (a\ge1),\qquad
f_{2a+3}=x^ay\ (a\ge0).
$$

用其中极阶在 $0,2,\ldots,K$ 的 $K$ 个函数，按极阶递增排列。$K=1$ 时仅取 $1$。行指标先按 $i$ 再按 $h=0,\ldots,m_i-1$ 排列，定义

$$
\mathcal M_{(i,h),j}=[u^h]f_j(x_i+u,\eta_i(u)),\qquad
\sigma_v=(-1)^{\sum_i h_i}
\prod_i\epsilon_i^{\,m_iK+\sum_{j>i}m_i m_j}.
$$

**合流公式。**

$$
W(v)=
\sigma_v\,\det\mathcal M\,
\frac{\prod_i(-\epsilon_i Z_i)^{h_i}}
     {\prod_{i<j,\ \epsilon_i=\epsilon_j}(x_j-x_i)^{m_i m_j}} .
\tag{3}
$$

**证明。** 先在复数上取 $x=\wp-b_2/12$，$b_2=a_1^2+4a_2$，$2y+a_1x+a_3=-\wp'$。于是 $x'(z)=-Z(z)$，每个 $f_j$ 在 $O$ 处的最高极项均为 $z^{-j}$。取 $\sigma(z)=z+O(z^5)$ 的 Weierstrass sigma 函数。Frobenius–Stickelberger 的行列式恒等式在这一基下为

$$
\det(f_j(w_a))_{a,j}
=\frac{\sigma(\sum_a w_a)\prod_{a<b}\sigma(w_a-w_b)}
       {\prod_a\sigma(w_a)^K}.
\tag{4}
$$

为核对常数，先固定一般位置的前 $K-1$ 个点。右侧由 $\sigma$ 的准周期性可知是最后一个变量的椭圆函数。两侧在 $O$ 以外无极点，在 $O$ 极阶至多为 $K$，并在前 $K-1$ 个点处消失。由属一曲线的 Riemann–Roch 定理，满足这些条件的空间是一维的。取 $w_K\to0$ 的最高极项，两侧各自变成 $K-1$ 阶公式，$K=1$ 的两侧均为 $1$。这也固定了行与列的符号。

设 $z_i$ 表示 $P_i$。将第 $i$ 组的 $m_i$ 个变量写成 $\epsilon_i z_i+\delta_{ia}$。两侧同除以组内 Vandermonde 乘积 $\prod_i\prod_{a<b}(\delta_{ib}-\delta_{ia})$，再令所有 $\delta_{ia}\to0$。左侧在各组做三角换基，由 $x'(\epsilon_i z_i)=-\epsilon_i Z_i$ 得

$$
\det\mathcal M\cdot\prod_i(-\epsilon_i Z_i)^{h_i}.
$$

右侧组内差给出 $(-1)^{\sum_i h_i}$。组间差使用

$$
\sigma(\epsilon_i z_i-\epsilon_j z_j)=
\begin{cases}
\epsilon_i(x_j-x_i)\sigma(z_i)^2\sigma(z_j)^2/\sigma(z_i+z_j),
 & \epsilon_i=\epsilon_j,\\
\epsilon_i\sigma(z_i+z_j), & \epsilon_i\ne\epsilon_j.
\end{cases}
$$

第一式用到了 $\sigma(u-v)\sigma(u+v)=(\wp(v)-\wp(u))\sigma(u)^2\sigma(v)^2$。分母 $\sigma(\epsilon_i z_i)^{m_iK}$ 再贡献符号 $\epsilon_i^{m_iK}$。在分母中 $\sigma(z_i)$ 的净幂次为

$$
m_iK-2m_i\sum_{j\ne i,\ \epsilon_j=\epsilon_i}m_j
=2v_i^2-v_i\sum_jv_j .
$$

所以右侧等于 $\sigma_v\prod_{i<j,\epsilon_i=\epsilon_j}(x_j-x_i)^{m_im_j}$ 乘以

$$
\frac{\sigma(\sum_i v_i z_i)}
{\prod_i\sigma(z_i)^{2v_i^2-v_i\sum_jv_j}
 \prod_{i<j}\sigma(z_i+z_j)^{v_iv_j}},
$$

末式即网多项式的复解析定义。这证明了 (3) 在特征零成立。

在整系数通用曲线的坐标环内，局部级数递推只须逆转 $Z_i$，详见 (5)。网多项式本身由 Stange 定理 4.6 属于逆转各 $x_j-x_i$ 后的通用环。该环在继续逆转 $Z_i$ 后仍无整数挠元，因为曲线方程对每个 $y_i$ 首一，未局部化时坐标环在 $\mathbb Z[a_1,a_2,a_3,a_4,a_6,x_1,\ldots,x_d]$ 上自由。特征零中的恒等式因而在该局部化环中成立，随后可约化到任意允许的特征。使用形式级数取系数避免了在小特征中除以 $h!$。

由 (3) 直接得到 $W(e_i)=W(e_i+e_j)=1$，$W(e_i-e_j)=x_j-x_i$，$W(2e_i)=Z_i$。还可以独立检查零点条件。$\det\mathcal M=0$ 当且仅当 $L(K[O])$ 中有非零函数在各 $\epsilon_iP_i$ 至少消失 $m_i$ 阶。总零点度已经达到 $K$，故这等价于 $\sum_i m_i[\epsilon_iP_i]-K[O]$ 为主除子，亦即 $\sum_i[v_i]P_i=O$。

## 3. 同时提升与显式大小界

将 $a_j,x_i,c_j$ 按幂基提升为 $\mathbb Z[T]$ 中次数小于 $m$、系数在 $[0,p)$ 内的多项式，沿用原符号。保留纵坐标为变量。记

$$
\begin{aligned}
L(X)&=a_1X+a_3,& M(X)&=X^3+a_2X^2+a_4X+a_6,\\
L_i&=L(x_i),& M_i&=M(x_i),\\
R&=\mathbb Z[T,Y_1,\ldots,Y_d]/(Y_i^2+L_iY_i-M_i)_{i=1}^d,\\
Z_i&=2Y_i+L_i,& C_i&=Z_i^2=L_i^2+4M_i,\\
D&=\prod_i C_i\prod_{i<j}(x_j-x_i).
\end{aligned}
$$

在 $R$ 中各点由同一条曲线的方程约束。$R$ 在 $\mathbb Z[T]$ 上有基 $Y_S=\prod_{i\in S}Y_i$，$S\subseteq\{1,\ldots,d\}$。无需假设 $R$ 为整环。原域上的赋值 $T\mapsto T\bmod f$，$Y_i\mapsto y_i$ 使 $D$ 非零，故可从 $R[1/D]$ 专门化到原域。

### 3.1 局部系数

暂时固定 $i$。写 $\eta_i(u)=\sum_{h\ge0}b_hu^h$，其中 $b_0=Y_i$ 或 $-Y_i-L_i$，由 $\epsilon_i$ 选择。记 $B_h=[u^h]M(x_i+u)$。比较系数得

$$
b_h=\frac{\epsilon_i Z_i}{C_i}
\left(B_h-a_1b_{h-1}-\sum_{j=1}^{h-1}b_jb_{h-j}\right)
\quad (h\ge1).
\tag{5}
$$

这用到了 $2b_0+L_i=\epsilon_iZ_i$。设 $U_h=C_i^{2h-1}b_h$，$h\ge1$。有 $U_1=\epsilon_iZ_i(B_1-a_1b_0)$，而 $h\ge2$ 时

$$
U_h=\epsilon_iZ_i\left(
 C_i^{2h-2}B_h-a_1C_i U_{h-1}
 -\sum_{j=1}^{h-1}U_jU_{h-j}\right).
\tag{6}
$$

所以 $U_h\in R$。给 (3) 中每行 $(i,h)$ 乘 $C_i^{2h}$ 即可清除行内分母。各组的总幂次为 $m_i(m_i-1)$。连同 (3) 的横坐标差分母，每个因子的幂次都不超过 $K^2$。于是对所有 $\|v\|_1\le H$，

$$
\mathcal W(v)=D^{H^2}W(v)\in R .
\tag{7}
$$

### 3.2 次数和系数

令 $n=\lceil\log_2q\rceil+2$，$A=2^n\ge8$。对 $F=\sum_S F_S(T)Y_S$ 定义

$$
\|F\|=\sum_S\|F_S\|_1 A^{4|S|},\qquad
\delta(F)=\max_{F_S\ne0}\big(\deg_T F_S+2m|S|\big),
$$

其中 $\|F_S\|_1$ 为整数系数绝对值之和。取 $\delta(0)=-\infty$。输入多项式的范数至多 $m(p-1)\le q-1<A$。因 $\|L_i\|\le2A^2$，$\|M_i\|\le4A^3$，有 $\|L_i\| A^4+\|M_i\|\le A^8$。又 $\delta(L_i)\le2m$，$\delta(M_i)\le3m$。因此每次用 $Y_i^2=M_i-L_iY_i$ 约化时两个界均不增加，得到

$$
\|FG\|\le\|F\|\|G\|,\qquad
\delta(FG)\le\delta(F)+\delta(G).
$$

以下界足以给素数和插值点的数量定上限。

| 对象 | 范数上界 | 加权次数上界 |
|---|---|---|
| $Z_i,b_0$ | $A^5$ | $2m$ |
| $C_i$ | $A^5$ | $4m$ |
| $B_h$，$h\ge1$ | $A^3$ | $2m$ |
| $x_j-x_i$ | $A^2$ | $m$ |
| $D$ | $A^{5d^2}$ | $4d^2m$ |

用 $\mathrm{Cat}_a$ 表示 Catalan 数。由 (6) 归纳可得

$$
\|U_h\|\le\mathrm{Cat}_{h-1} A^{20h-6}\le A^{21h},
\qquad \delta(U_h)\le (12h-2)m.
$$

确切地说，$h=1$ 时范数至多 $A^{12}$。对 $h\ge2$，二次卷积项的范数至多 $\mathrm{Cat}_{h-1} A^{20h-7}$，这里用 $\sum_{j=1}^{h-1}\mathrm{Cat}_{j-1}\mathrm{Cat}_{h-j-1}=\mathrm{Cat}_{h-1}$。线性项至多 $\mathrm{Cat}_{h-2}A^{20h-15}$，常数项至多 $A^{10h-2}$，相加仍在所给界内。次数由 (6) 三类项分别至多 $(8h-4)m,(12h-7)m,(12h-2)m$ 得出。

清分母的矩阵每个元素范数至多 $A^{30K}$，加权次数至多 $16Km$。事实上 $0\le j\le h$ 时 $C_i^{2h}b_j$ 的两个界为 $A^{21h+5}$ 和 $(12h+2)m$。再与 $(x_i+u)^a$ 的系数卷积，后者范数和至多 $(A+1)^a$，次数至多 $am$，且 $a\le K$。故行列式范数至多 $K! A^{30K^2}\le A^{31K^2}$，次数至多 $16K^2m$。式 (3) 中的 $Z_i$ 各幂合计最多再贡献 $A^{3K^2}$ 与 $K^2m$。式 (7) 剩下的乘子是 $D^{H^2}$ 各因子的一部分，逐因子相乘给出至多 $A^{5d^2 H^2}$ 与 $4d^2 H^2m$。综上，

$$
\boxed{\|\mathcal W(v)\|\le A^{40d^2 H^2},\qquad
       \delta(\mathcal W(v))\le24d^2 H^2m.}
\tag{8}
$$

这一步逐因子计费，无需从被除多项式的范数推断商的范数。

### 3.3 通用系数与参数代换

上面的证明还给出一个先清分母、再代换的版本。保留 $a_1,a_2,a_3,a_4,a_6,x_1,\ldots,x_d$ 为独立变量，在它们生成的整系数多项式环上作相同的自由代数扩张。以各变量的总次数代替 $\deg_T$，取 $m=1,A=8$。式 (5) 至 (8) 逐字适用，因为输入变量的系数绝对值和为 $1$，次数为 $1$。特别地，

$$
D^{H^2}W(v)=\sum_S F_{v,S}(\mathbf a,\mathbf x)Y_S,\qquad
\deg F_{v,S}+2|S|\le 24d^2H^2,\qquad
\sum_S\|F_{v,S}\|_1\le 8^{40d^2H^2}.
$$

若代入若干参数的多项式，每个输入的总次数至多 $e\ge1$、系数绝对值和至多 $A_0\ge8$，则也可直接在第 3.2 节中改取 $m=e,A=A_0$。如果输入是同分母的有理函数 $N_i/B_0$，分子、分母均满足上述次数与范数界，取 $U_0=24d^2H^2$。每个 $B_0^{U_0} F_{v,S}(\mathbf N/B_0)$ 都是次数至多 $eU_0$ 的多项式，范数和至多 $8^{40d^2H^2}A_0^{U_0}$。这是逐单项式齐次化的直接结果。

这一代换在通用环清分母之后进行。即使曲线在某个参数值处有奇点，多项式系数仍有定义。若要在该值把它们除回原网值，则必须另行保证 $D$ 及所用参数分母可逆，或给出相应的正则延拓。

具体地，[Tate 形式展开的式 (3)](tate-cusp.md) 给出的 $a_j(s),x_i(s)$ 对 $s$ 的次数至多 $2$，对 $T$ 的次数小于 $m$，绝对系数和至多 $A_1=4+mp+2\lambda_d^2$。设通用环中已约化的一个基系数总次数至多 $L$、绝对系数和至多 $2^a$。那么代入后对 $s,T$ 的次数分别至多 $2L,mL$，绝对系数和至多 $2^aA_1^L$。取 $s=1$ 不会增大这一范数。该族的 $\xi_i=\lambda_i(\lambda_i-1)$，在结点纤维有

$$
D(0,T)=\prod_i \big(\xi_i(2\lambda_i-1)\big)^2
\prod_{i<j}(\xi_j-\xi_i)\ne0.
$$

因此在排除其素因子后，$D$ 在 $s$ 的截断幂级数环中是单位。这里估计的是关于 $s,T$ 的整系数多项式。中间 Tate 参数 $t(s)=-s+O(s^2)$ 只用于求这些多项式的截断值，无需对 $t(s)$ 的高阶有理系数使用 CRT。

## 4. 小素数、插值与 Walsh 反演

把每个 $Q_j$ 换为 $Q_j+J_j$，定义

$$
\mathcal F=\sum_{z\in\mathcal B}
\prod_{\alpha=1}^{t}\mathcal W(v_\alpha(z))
\prod_{j=1}^{s}c_j^{Q_j(z)+J_j}\in R.
$$

由 (8)，在自由基中每个系数多项式的次数至多 $U$，每个整数系数绝对值小于 $2^{L_0-2}$，其中

$$
U=m(24t d^2 H^2+2J),\qquad
L_0=3+\lceil\log_2(1+|\mathcal B|)\rceil+n(40t d^2 H^2+2J).
$$

记 $\Delta(T)$ 为提升曲线的 Weierstrass 判别式。多项式

$$
V(T)=\Delta(T)D(T)\prod_j c_j(T)
$$

在原域的取值非零。选择其任一非零整数系数 $v_0$。对满足

$$
r>U+\deg V+3,\qquad r\nmid 6pv_0
$$

的素数 $r$，$V\bmod r$ 非零，故可在 $\mathbb F_r$ 中找到至少 $U+1$ 个 $\tau$ 使 $V(\tau)\ne0$。素数只须取 $L_0$ 个。为见其上界，设 $N=L_0+U+\deg V+\lceil\log_2|6pv_0|\rceil+16$。由

$$
2^{2u}/(2u+1)\le \binom{2u}{u}\le(2u)^{\pi(2u)}
$$

可知 $\pi(4N^2)>N$。右侧不等式由每个素数在二项式中贡献的素数幂至多 $2u$ 得到。去掉过小和整除 $6pv_0$ 的素数后仍有足量素数，试除即可列出。$\deg V$ 和 $\log_2(1+|v_0|)$ 均为输入长度的多项式量级。

固定这样的 $r,\tau$，下文暂略 $\tau$。所有 $C_i$ 均在 $\mathbb F_r^\times$ 中，故都在**同一个** $\mathbb F_{r^2}$ 中有平方根 $u_i$。对每个 $\varepsilon\in\{\pm1\}^d$，取

$$
Y_i=\frac{\varepsilon_i u_i-L_i}{2}.
$$

所得 $d$ 个点在同一条光滑曲线上，横坐标两两不同，且 $Z_i=\varepsilon_i u_i\ne0$。记按此取值算出的 $\mathcal F$ 为 $F_\varepsilon$。在辅助域中改用 $Z_S=\prod_{i\in S}(2Y_i+L_i)$ 作基，有

$$
[Z_S]\mathcal F=
2^{-d}\left(\prod_{i\in S}u_i^{-1}\right)
\sum_{\varepsilon\in\{\pm1\}^d}
\left(\prod_{i\in S}\varepsilon_i\right) F_\varepsilon .
\tag{9}
$$

这是符号群上字符的正交关系。将 $Z_S$ 展开回 $Y_S$ 后，各系数都属于 $\mathbb F_r$，因为它们恰是 $\mathcal F$ 的基系数模 $r$、$T=\tau$ 的值。对 $U+1$ 个 $\tau$ 插值，再逐个整数系数做有符号 CRT。模数乘积至少为 $2^{L_0}$，故恢复唯一。最后代回原域并除以 $D^{tH^2}\prod_j c_j^{J_j}$，得到 (1)。即使原特征为 $2$，这里也没有在原域除以 $2$，所有 Walsh 反演及换基都在奇特征辅助域中完成。

## 5. 小曲线上的准周期性

现在只须在固定的 $r,\tau,\varepsilon$ 下计算 $F_\varepsilon$。先构造辅助点生成的群 $G$，记 $g=|G|\le(r+1)^2$，并写

$$
\rho(v)=\sum_i[v_i]P_i,\qquad
\Lambda=\ker\rho.
$$

由 (3) 的零点判据，$\Lambda=W^{-1}(0)$。当 $d\ge2$ 时，$O,\pm P_1,\pm P_2$ 互异，故 $g\ge5$。$d=1$ 时有 $g\ge3$。

### 5.1 构造小指标的周期数据

枚举群中由各 $P_i$ 和 $-P_i$ 生成的路径，用广度优先遍历为每个 $h\in G$ 选择代表 $u(h)\in\mathbb Z^d$，使 $\rho(u(h))=h$，$u(O)=0$，$\|u(h)\|_1<g$。下列向量生成 $\Lambda$，

$$
e_i+u(h)-u(h+P_i)\qquad(1\le i\le d,\ h\in G).
$$

每个向量都属于核。沿任一表示核向量的闭路径求和，各代表相消，反向边对应相反数。这证明了生成性。求列 Hermite 标准形，取核的一组列基 $\lambda_i$ 组成矩阵 $L$。其行列式绝对值为 $g$，各元素绝对值至多 $g$。

以下先设 $g\ge4$。据 [Akbary、Bleaney 与 Yazdani 的定理 1.12 及式 (1.12)](https://www.cs.uleth.ca/~akbary/ABY.pdf)，存在 $\xi$ 和双线性乘法因子 $\chi$。在 $h=\rho(v)\ne O$ 的陪集，令 $a=L^{-1}(v-u(h))\in\mathbb Z^d$，则

$$
W(v)=W(u(h))
\prod_i \xi(\lambda_i)^{a_i^2}\chi(\lambda_i,u(h))^{a_i}
\prod_{i>j}\chi(\lambda_i,\lambda_j)^{a_i a_j}.
\tag{10}
$$

这里所有常数均可从小指标求得。写 $D_\lambda(w)=W(w+\lambda)/W(w)$，只在 $w\notin\Lambda$ 时使用。对任意所需的 $w$，选 $z'$ 使 $z',z'+w\notin\Lambda$，则

$$
\chi(\lambda,w)=D_\lambda(z'+w)/D_\lambda(z'),\qquad
\xi(\lambda)=D_\lambda(e_1)/\chi(\lambda,e_1).
$$

可从群代表中选 $z'$，因为至多排除两个群元素。所需 $W$ 的指标一范数均为 $O((d+1)g)$。按 (3) 与 (5) 直接在辅助域计算行列式，位成本为 $\operatorname{poly}(d,r)$，即使行列式阶数大于特征也适用。

### 5.2 阶为三时的补充

若 $g=3$，则 $d=1$，记 $c=W(2)\ne0$。当 $3\mid a$ 时 $W(a)=0$。其余指标满足

$$
W(a)=(-1)^{\lfloor a/3\rfloor}c^{(a^2-1)/3}.
\tag{11}
$$

确实，由 [Stange 命题 3.4 的乘法公式与定理 3.7 的网递推](https://arxiv.org/pdf/0710.1316)，$W(4)=\Psi_2([2]P_1)W(2)^4=-c^5$，又

$$
W(a+3)W(a-3)=W(a+1)W(a-1)W(3)^2-W(4)W(2)W(a)^2
=c^6W(a)^2 .
$$

式 (11) 满足该递推，并与 $a=-2,-1,1,2$ 相符。这些初值对每个非零剩余类给出了相邻两项，递推在这些类上从不除以零。固定 $a\bmod 3$ 后，符号的指数是仿射式。

### 5.3 对所有网因子联合划分

构造同态

$$
\nu(z)=\big(\rho(A_\alpha z)\big)_{\alpha=1}^t\in G^t,\qquad
\mathcal G=\operatorname{im}\nu,\qquad M_*=|\mathcal G|.
$$

在固定 $\gamma\in\mathcal G$ 的纤维上，每个 $h_\alpha=\gamma_\alpha+\rho(b_\alpha)$ 均已固定。只要其中一个为 $O$，这一纤维的贡献便为零。其余情形使用 (10) 或 (11)。选 $\mathbb F_{r^2}^\times$ 的生成元 $\omega$，群阶记为 $\kappa=r^2-1$。通过枚举乘法表取得所需非零常数的指数。这样，纤维上的整个被加项，包括清分母的固定因子与各 $c_j$ 幂，都可表示为

$$
\omega^{R_\gamma(z)},\qquad
R_\gamma\in\mathbb Q[z_1,\ldots,z_k],\qquad \deg R_\gamma\le2 .
\tag{12}
$$

这是因为 $a=L^{-1}(A_\alpha z+b_\alpha-u(h_\alpha))$ 对 $z$ 仿射。$R_\gamma$ 在该纤维与盒的交上取整数值。纤维外只把它视为有理多项式。

重复第 5.1 节的路径构造，用生成元 $\nu(e_j)$ 枚举 $\mathcal G$，取 $\nu(w_\gamma)=\gamma$，计算 $\ker\nu$ 的列基 $L_*$。其指数为 $M_*$。记 $e(u)=\exp(2\pi i u)$。对偶商给出精确的纤维指示式

$$
\mathbf 1_{\nu(z)=\gamma}
=\frac1{M_*}\sum_{\ell\in L_*^{-T}\mathbb Z^k/\mathbb Z^k}
 e\big(\ell^{T}(z-w_\gamma)\big).
\tag{13}
$$

商的 $M_*$ 个代表可由三角标准形枚举。两次求整格标准形只涉及多项式位长的整数矩阵，可用 [Kannan 与 Bachem 的多项式时间算法](https://doi.org/10.1137/0208040)。

总有 $M_*\le g^t$。若 $A_\alpha=\sum_{\ell=1}^{h}a_{\alpha\ell}B_\ell$，其中 $a_{\alpha\ell}$ 为整数标量，则 $\nu$ 经过 $G^h$ 分解，从而 $M_*\le g^h$。因此只要 $h$ 固定，即使有很多平移、固定倍数或重复网因子，也能保留第 1 节的多项式成本。若 $t$ 可变且无其他结构，下面的成本须显式保留 $M_*$。

## 6. 变成一般二次指数和并精确舍入

选 $\mathbb F_{r^2}$ 在 $\mathbb F_r$ 上的一组基。对其中任意一个坐标，令 $f_a$ 表示 $\omega^a$ 的该坐标在 $[0,r)$ 中的整数代表，定义

$$
\widehat f_j=\sum_{a=0}^{\kappa-1} f_a\, e(-ja/\kappa).
$$

令 $\Gamma$ 为上节中所有 $h_\alpha\ne O$ 的纤维标签。每个被加项坐标的整数代表之和等于

$$
\frac{1}{M_*\kappa}
\sum_{\gamma\in\Gamma}
\sum_{\ell\in L_*^{-T}\mathbb Z^k/\mathbb Z^k}
\sum_{j=0}^{\kappa-1}\widehat f_j\,
\mathcal T\!\left(
\ell^T(z-w_\gamma)+jR_\gamma(z)/\kappa
\right).
\tag{14}
$$

对固定 $z$，先把 (13) 的字符相加，纤维外的贡献恰好消失。对剩下的纤维，$R_\gamma(z)$ 为整数，故普通循环群 Fourier 反演适用。这解释了纤维外出现非整数指数时 (14) 仍然成立的原因。

每个坐标至多调用 $M_*^2\kappa$ 次 (2)。设

$$
\varepsilon_0=\big(32 M_*(\kappa r+|\mathcal B|+1)\big)^{-1}.
$$

把 $\widehat f_j$ 和 $\mathcal T$ 分别近似到绝对误差 $\varepsilon_0$ 以内，之后精确地对二进有理近似值做乘加。有 $|\widehat f_j|\le\kappa r$，$|\mathcal T|\le|\mathcal B|$，故 (14) 的总误差至多

$$
M_*\varepsilon_0(\kappa r+|\mathcal B|+\varepsilon_0)\le 1/32 .
$$

取实部舍入到最近整数，再模 $r$，即可恢复该坐标。计算 $\widehat f_j$ 时可直接枚举，先把有理相位约化模一，再按 $\varepsilon_0/(\kappa r)$ 的绝对误差求单位根。所需位数为 $O(1+\log M_*+\log r+\log(1+|\mathcal B|))$。由 $|\det L|=g$ 和 $|\det L_*|=M_*$，以及输入的有理系数位长界，构成 (14) 的有理二次多项式也只需多项式位长。

外层共有 $L_0$ 个素数，每个素数有 $U+1$ 个插值点，每个点有 $2^d$ 个符号选择。所有辅助域构造、群表、行列式、插值、Walsh 反演和 CRT 的代价合计为 $2^{O(d)}\operatorname{poly}(b,H,J,\max M_*)$，其中最大值遍及所用的辅助曲线与符号选择。固定 $t$ 或上节的 $h$ 时，$M_*$ 至多为 $r$ 的固定次幂，遂得第 1 节的归约。

## 7. 与多因子求和的关系

把 $v(z)$ 换成数字乘积等二次映射，会令 (10) 中的 $a_i a_j$ 成为至多四次的多项式。若用 $1-W(v)^{q-1}$ 直接表示零点，(8) 中的累计提升高度界会被乘上 $q-1$。这两种修改都超出了第 1 节给出的 $L_q[1/2,O(1)]$ 充分条件。

[前缀计数恒等式](prefix-identity.md) 保留仿射指标，但网因子与[正则化网商](net-quotient.md)的数目随维数增长。此时第 5 节的联合像上界可能过大。[Tate 形式展开](tate-cusp.md) 沿用第 2、3 节的分母、次数与高度估计，另行处理多因子求和，因而无需假定这一联合像很小。
