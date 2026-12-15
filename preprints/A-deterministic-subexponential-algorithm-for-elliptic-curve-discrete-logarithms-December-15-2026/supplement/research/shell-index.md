# 剩余类壳权的模群降层与显式平均代价

本笔记证明一个方法限制。对[主稿的壳编码](../paper/residue.tex)，若用乘法单位重排余类，再用较大模群的指数控制 Sturm 截断阶，则显式使用的重排数乘模群指数至少为 $B^2/\pi^2$。这个结论允许任意权、原特征二、三以及多层之间相关的重排。其证明只检查常数项、一次项和 Weil 表示的两个生成元。

这排除了把 $\Gamma_1$ 换成 $\Gamma_0$、再逐个计算乘法平均来取得 $B^{13/8}$ 的做法。它没有给出公共壳权最短截断阶的下界。若能直接证明更短的特殊 theta 系数关系，或者一次同时算出整个轨道的贡献，下面的乘积估计不排除这样的改进。

## 1. 一次项区分全部单位轨道

沿用主稿的 $A,B,D,u,\epsilon$ 和 $Q(r,s)=r^2+\epsilon rs+s^2$。具体地，取下列任意一行，均有 $\gcd(B,D)=1$。

| 条件 | $B$ | $u$ | $\epsilon$ | $D$ |
|---|---|---|---|---|
| $A\ge2$ 偶 | $A^2+1$ | $A$ | $0$ | $4$ |
| $A\ge3$ 且 $3\mid A$ | $A^2+A+1$ | $-A$ | $1$ | $3$ |

置 $U=(\mathbb Z/B\mathbb Z)^\times$，$W=\langle-1,u\rangle\subset U$，$N=DB$。对任意 $j\ge1$、$z\in(\mathbb Z/B\mathbb Z)^j$，令

$$
\theta_z(\tau)=
\sum_{r+us\equiv z\bmod B}
\mathfrak q^{\sum_i Q(r_i,s_i)},\qquad
\mathfrak q=\exp(2\pi\mathrm i\tau).
$$

定义列族 $V_t=(\theta_{tz})_z$，$t\in U$。考虑复系数，或在任意 $p\nmid N$ 的代数闭域中逐系数约化。

**引理 1。** $V_t$ 只取决于 $tW$，各 $tW\in U/W$ 对应的列族线性无关。

**证明。** 令 $\omega^2-\epsilon\omega+1=0$。直接算得 $\operatorname{Norm}(r+\omega s)=Q(r,s)$，且模 $B$ 可以把 $\omega$ 送到 $u$。乘上 $-1$ 或 $\omega$ 都是保持 $Q$ 的整可逆变换。第一行的四个范数一元素映到 $\{\pm1,\pm u\}$，第二行的六个映到 $\{\pm1,\pm u,\pm(1-u)\}$。给定的 $A$ 保证这些值两两不同，且它们恰为 $W$。因此对 $v\in U$，

$$
[\mathfrak q]\,\theta_{t(v,0,\ldots,0)}=1_{\,tv\in W}.
\tag{1}
$$

因为第一个坐标的余类非零，范数一必须全部由它贡献。每个非零的系数都恰好等于一，模任何允许的素数也成立。取各单位陪集的逆代表即得到单位矩阵。$\square$

## 2. 模群的两个必要条件

设 $L=\ker(\mathbb Z^2\to\mathbb Z/B\mathbb Z)$，映射为 $(r,s)\mapsto r+us$。以 $2Q$ 为平方范数，$L$ 在基 $(B,0),(-u,1)$ 下的 Gram 矩阵为

$$
G=B\begin{pmatrix}2B&\epsilon-2u\\\epsilon-2u&2\end{pmatrix}.
$$

因此层整除 $N$。在判别群 $\mathcal D=(L^\vee/L)^j$ 中，
$H=(\mathbb Z^2/L)^j\simeq(\mathbb Z/B\mathbb Z)^j$ 是等方子群，具有阶为 $B$ 的元素。写 $q_{\mathcal D}$ 为其判别二次型，$(\ ,\ )$ 为对应的双线性型，均取值模一。写 $\mathrm e(x)=\exp(2\pi\mathrm i x)$。对全体判别群陪集取 theta 列向量 $\boldsymbol\theta$，上述的 $\theta_z$ 是 $H$ 上的分量。标准变换为

$$
\boldsymbol\theta|_j\gamma=\rho(\gamma)\boldsymbol\theta,\qquad
\rho(T)e_\delta=\mathrm e(q_{\mathcal D}(\delta))e_\delta,\qquad
\rho(S)e_\delta=
\frac{(-\mathrm i)^j}{\sqrt{|\mathcal D|}}
\sum_{\beta\in\mathcal D}\mathrm e(-(\delta,\beta))e_\beta ,
$$

其中 $S=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$，
$T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$。这些式子由平移和 Poisson 求和得到，亦见 [Strömberg，Weil 表示及引理 5.12–5.13](https://arxiv.org/pdf/1108.0202#page=16)。因 $|\mathcal D|=(DB^2)^j$，对 $p\nmid N$，各矩阵及逆矩阵可在含相应根的数域取 $p$ 上方的素理想约化。下文关于约化的稳定性，均指这些尖点展开变换后的形式级数等式。

对 $h\in\mathcal D$ 置

$$
X_h e_\delta=e_{\delta+h},\qquad
Z_h e_\delta=\mathrm e((h,\delta)) e_\delta,\qquad
P_h(v,w)=\mathrm e(vw q_{\mathcal D}(h))\,X_{wh} Z_{vh}.
$$

由上述两个生成元公式，直接有

$$
\begin{aligned}
\rho(S)P_h(v,w)\rho(S)^{-1}&=P_h(-w,v),\\
\rho(T)P_h(v,w)\rho(T)^{-1}&=P_h(v+w,w).
\end{aligned}
$$

例如 $S$ 将 $Z_h,X_h$ 分别送到 $X_h,Z_{-h}$，交换顺序给出 $\mathrm e(-2vwq_{\mathcal D}(h))$。故对 $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ 有

$$
\rho(\gamma)P_h(v,w)\rho(\gamma)^{-1}=P_h(av+bw,cv+dw).
\tag{2}
$$

**常数项约束。** 记 $v_*=\rho(\gamma)e_0$。对 $h\in H$，因 $Z_h e_0=e_0$ 且 $q_{\mathcal D}(h)=0$，(2) 给出

$$
X_{ch}Z_{ah}v_*=v_*,\qquad (v_*)_{ch}=(v_*)_0 .
\tag{3}
$$

正定性保证 $\boldsymbol\theta$ 的常数向量正好是 $e_0$，故 $v_*$ 是变换后的常数向量。(3) 没有假设 $(v_*)_0$ 非零。

**余类置换。** 若 $N\mid c$，则对所有 $h\in\mathcal D$ 均有 $ch=0$ 且 $c q_{\mathcal D}(h)=0$，由 (2) 得 $Z_{ah}v_*=v_*$。因 $a$ 模 $N$ 可逆，配对非退化，故 $v_*=\lambda e_0$，其中 $\lambda\ne0$。模 $p$ 时同样成立，因为阶整除 $N$ 的单位根在约化后仍互异。再对 $P_h(0,1)$ 用 (2)，得到

$$
\rho(\gamma)e_h=\lambda\mathrm e(bd q_{\mathcal D}(h))e_{dh}.
$$

于是对 $t\in U$，

$$
V_t|_j\gamma=\lambda V_{at}.
\tag{4}
$$

这是对整个列族的等式，$\lambda$ 与 $t,z$ 无关。取逆代表的变换约定只会将 $a$ 换为 $d$，不改变以下指标。

## 3. 重排数乘群指数

允许 $r$ 层有不同参数 $B_i,D_i,N_i,U_i,W_i,j_i$，层的变量 $\tau_i$ 相互独立。定义

$$
\mathcal A=\prod_{i=1}^r U_i/W_i,\qquad
V_{\mathbf t}(\mathbf z)=\prod_{i=1}^r\theta_{t_i z_i}(\tau_i),\qquad
F_c=\sum_{\mathbf t\in\mathcal A} c_{\mathbf t} V_{\mathbf t}.
$$

各层的群分别作用于各自变量。允许 $c$ 对各层作任意耦合。由 (1) 的张量积，$V_{\mathbf t}$ 仍线性无关。

**定理 2。** 取一个系数子空间 $\mathcal C$，其中至少一个向量 $c$ 满足 $\sum_{\mathbf t} c_{\mathbf t}\ne0$。记

$$
R=\left|\bigcup_{c\in\mathcal C}\operatorname{supp}(c)\right|.
$$

若 $\{F_c:c\in\mathcal C\}$ 在有限指数子群 $\Gamma\subseteq \mathrm{SL}_2(\mathbb Z)^r$ 的逐变量变换下稳定，则

$$
\boxed{\displaystyle
R\,[\mathrm{SL}_2(\mathbb Z)^r:\Gamma]\ \ge\
\prod_{i=1}^r\left(
\frac{B_i^2}{|W_i|}
\prod_{\ell\mid B_i,\ \ell\ \mathrm{prime}}(1-\ell^{-2})\right)
\ \ge\ \prod_{i=1}^r\frac{B_i^2}{\pi^2}.}
\tag{5}
$$

这里稳定包括只取一维子空间并允许非平凡特征的情形。

**证明。** 取 $\gamma=(\gamma_i)_i\in\Gamma$，写 $c_i'$ 为 $\gamma_i$ 的下左元。对各层取 $z_i=c_i'(1,0,\ldots,0)$。由 (3)，任意 $F_c$ 经 $\gamma$ 变换后，在 $\mathbf z$ 和 $\mathbf0$ 的多元常数项相同。由于变换后的集合仍是整个给定子空间，这一等式在所有未变换的 $F_c$ 上也成立。可是未变换时的多元常数项为

$$
1_{\mathbf z=0}\sum_{\mathbf t} c_{\mathbf t}.
$$

因此 $\mathbf z=0$，即所有 $B_i\mid c_i'$。故

$$
\Gamma\subset G_B=\prod_i\Gamma_0(B_i).
$$

置 $G_N=\prod_i\Gamma_0(N_i)$、$\Gamma'=\Gamma\cap G_N$。由 (4)，$G_N$ 在指标 $\mathcal A$ 上通过左上元作群平移。此映射 $G_N\to\mathcal A$ 满射。事实上每个模 $B_i$ 的单位都可提升为模 $N_i$ 的单位 $a$，再取 $d$ 为其逆代表，$c=N_i,b=(ad-1)/N_i$ 即可。令 $\Delta$ 为 $\Gamma'$ 的像。由于 $V_{\mathbf t}$ 线性无关，所有支持的并必须在 $\Delta$ 的平移下稳定，故 $R\ge|\Delta|$。同时

$$
[G_B:\Gamma]\ge[G_N:\Gamma']\ge|\mathcal A|/|\Delta|.
$$

第一个不等式可由自然的陪集单射得到。结合
$[\mathrm{SL}_2(\mathbb Z):\Gamma_0(B_i)]=B_i\prod_{\ell\mid B_i}(1+1/\ell)$
和 $|U_i|=\varphi(B_i)$ 给出 (5) 第一式。第二式由 $|W_i|\le6$ 和 $\prod_\ell(1-\ell^{-2})=6/\pi^2$ 得到。$\square$

**模特征限制。** 若 $\mathcal C$ 一维，则 (4) 中的平移对其系数向量必为标量作用。系数和非零迫使这个标量为一。因此系数向量在 $\Delta$ 的每个轨道上常值，若 $p\mid |\Delta|$ 就不可能有非零系数和。例如 $p=2$、$A=3$、$B=13$ 时，$|U/W|=2$，约化后不能靠归一化全部单位平均取得系数和一。

**对费用的含义。** 单层若让所有列族都变成 $\Gamma_0(N)$ 上的标量模形式，显式重排至少需要 $\varphi(B)/|W|$ 项。若选择中间子群，按指标取得的 Sturm 上界也相应增大。若对多层使用各自的标量子群和矩形截断，(5) 直接约束显式重排数乘这些指标的乘积。取 $r=2g$、各 $B_i=B$，主稿参数给出 $\pi^{2r}=Y^{o(1)}$，故这种费用至少为 $Y^{4-o(1)}$。只用一个共同单位同时重排各层不能使独立模群的每个因子都降到 $\Gamma_0$。对一般非直积子群，(5) 仍给出指数限制，本节没有假定存在与该指数成正比的多元 Sturm 算法。

## 4. 仅有全纯性为什么不够

单独考虑特征零、全部 $\Gamma_1(N)$ 模形式。设 $N>4$，$\mu=[\mathrm{SL}_2(\mathbb Z):\Gamma_1(N)]/2$。对任意偶数 $k\ge4$，存在权 $k$ 的全纯模形式 $f$ 满足

$$
\operatorname{ord}_{\infty}f\ \ge\ (k-2)\mu/12,\qquad
[\mathfrak q^0](f|_k S)\ne0 .
$$

证明如下。设 $X=X_1(N)$ 的属为 $g_X$，$C$ 为约化尖点除子，$s=\deg C\ge2$。群无椭圆点，尖点 $0,\infty$ 不等价。由双曲面积公式有 $2g_X-2+s=\mu/6$。模形式与线丛截面的对应可参见 [Diamond–Im §12.1](https://wstein.org/edu/Fall2003/252/references/diamond-im/Diamond-Im-Modular_forms_and_modular_curves.pdf#page=34)。对偶数权可直接看 $f(\tau)(d\tau)^{k/2}$，故线丛是 $\mathcal L=(K_X+C)^{\otimes k/2}$，次数 $k\mu/12$。在 $\infty$ 处要求消失 $m=(k-2)\mu/12$ 阶后，剩余次数为 $2g_X-2+s\ge2g_X$。再减去点 $0$，次数仍大于 $2g_X-2$，由 Riemann–Roch 截面维数恰降一。故存在所求截面。

这只说明把全部 $\Gamma_1$ 模形式当作待处理空间时，不能仅凭全纯性把截断阶缩到 $B^{13/8}$。主稿实际使用的 theta 乘积子空间可能有额外关系，该子空间中的最短公共壳权仍未由此确定。

## 5. 直接插值两层进位会产生满深度

下面检验另一条路线。用同一个形式变量同时处理相邻两层时，若能以 $B^{13/4}$ 的代价处理两层，平均到一层就达到了 $B^{13/8}$。这里对实际的带进位输出构造一个例子，说明直接用有理多项式插值进位、拆分各齐次部分，再用完整准模形式空间的消失判据，不能取得这个改进。它不使用[逐个固定第一层整数输出时边缘独立的假设](../notes/residue-shell.md)。

### 5.1 真实的两层标签

先取每层一个数位。对 $v=(r,s)\in\mathbb Z^2$ 记 $\lambda(v)=r+us$，$v,w$ 为两个数位向量。实际输出是

$$
y=\lambda(v)+B\lambda(w)\pmod{B^2},\qquad R=Q(v)+Q(w).
$$

在相同变量 $\mathfrak q$ 上给每个 $y$ 定义 $\vartheta_y=\sum_{v,w\text{ 输出 }y}\mathfrak q^R$。给定任意整数权 $b_y$，要研究 $\sum_y b_y\vartheta_y$。固定模 $B$ 的中心代表 $z,t$，分别为 $\lambda(v),\lambda(w)$ 的剩余类，进位

$$
h=\frac{\lambda(v)-z}{B}
$$

是整数，因而 $b_y=b_{z+B(t+h)}$。对 $R\le M$，利用 $Q(v)\ge \|v\|^2/2$ 和 $1+u^2\le B$，有 $|h|\le T=\lceil\sqrt{2M/B}+1/2\rceil$。

在 $-T,\ldots,T$ 上作唯一的次数 $\le 2T$ 的有理多项式插值

$$
P_{z,t}(h)=b_{z+B(t+h)}.
$$

记 $G$ 为把 $\sum_y b_y\vartheta_y$ 每项的权替换为 $P_{z,t}((\lambda(v)-z)/B)$ 后所得的无限级数。前 $M+1$ 个系数完全相同。此处先在特征零工作。

### 5.2 一个最高次数系数

取 $b_y=1_{B\mid y,\ B^2\nmid y}$，这是一个常数项为零、标签系数和不为零的组合。令

$$
a_{z,t}=B^{-2T}[h^{2T}]P_{z,t}(h).
$$

因 $P_{0,0}(h)$ 在插值节点上取值为 $1-1_{B\mid h}$，Lagrange 公式给出

$$
a_{0,0}=\frac{(-1)^{T+1}}{B^{2T}(2T)!}
\sum_{\substack{-T\le h\le T\\ B\mid h}}(-1)^h\binom{2T}{T+h}\ne0.
\tag{6}
$$

事实上，求和部分由有限 Fourier 正交性等于

$$
\frac{1}{B}\sum_{j=0}^{B-1}
\left(2-2\cos(2\pi j/B)\right)^T>0.
$$

这是因为 $\sum_h(-1)^h\binom{2T}{T+h}X^h=(2-X-X^{-1})^T$。这个非零性不要求 $T<B$。

### 5.3 Jacobi 变量的二次项不会自行消失

取

$$
\Theta_{z,t}(\tau,\xi)=
\sum_{\lambda(v)\equiv z,\ \lambda(w)\equiv t\bmod B}
\mathfrak q^{Q(v)+Q(w)}\mathrm e(\xi\lambda(v)),\qquad
\Theta_{z,t}^{[m]}=(2\pi\mathrm i)^{-m}
\partial_\xi^m\Theta_{z,t}(\tau,0).
$$

设 $G_Q=\left(\begin{smallmatrix}2&\epsilon\\\epsilon&2\end{smallmatrix}\right)$，$\kappa=(1,u)G_Q^{-1}(1,u)^\top>0$。对 $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\Gamma_1(N)$ 有

$$
\Theta_{z,t}\!\left(\gamma\tau,\frac{\xi}{c\tau+d}\right)
 = (c\tau+d)^2
 \exp\!\left(\frac{\pi\mathrm i\,\kappa c\xi^2}{c\tau+d}\right)
 \Theta_{z,t}(\tau,\xi).
\tag{7}
$$

具体地，第一层实内积中的方向向量为 $G_Q^{-1}(1,u)^\top$，其平方长为 $\kappa$。对全体判别群陪集保留这个方向的线性指数，作第 2 节的 Poisson 变换时配方恰多出 $\exp(\pi\mathrm i\kappa\xi^2/\tau)$，平移矩阵不多出因子。复合这两个变换得到 (7) 的标量因子和第 2 节的同一陪集矩阵。在 $\Gamma_1(N)$ 上，该矩阵对所选等方陪集作用平凡，见 [Strömberg 引理 5.12、5.13](https://arxiv.org/pdf/1108.0202#page=16)。取导数即得

$$
\Theta_{z,t}^{[m]}(\gamma\tau)
=\sum_{r=0}^{\lfloor m/2\rfloor}
\frac{m!}{r!(m-2r)!}
\left(\frac{\kappa}{4\pi\mathrm i}\right)^r
c^r (c\tau+d)^{2+m-r}\Theta_{z,t}^{[m-2r]}(\tau).
\tag{8}
$$

在 $G$ 中，关于 $\lambda(v)$ 的最高次数部分是 $\sum_{z,t} a_{z,t}\Theta_{z,t}^{[2T]}$，它具有权 $2+2T$。式 (8) 中 $r=T$ 的系数为

$$
\frac{(2T)!}{T!}\left(\frac{\kappa}{4\pi\mathrm i}\right)^T
\sum_{z,t} a_{z,t}\Theta_{z,t}^{[0]}.
$$

这个函数在无穷尖点的常数项由 (6) 保证非零。对于固定 $\tau$，$\Gamma_1(N)$ 的 $(c,c\tau+d)$ 在复平面二次笛卡尔积中 Zariski 稠密。只须取 $c$ 为任意非零的 $N$ 倍数及 $d=1+kc$，对应矩阵可取 $a=1,b=k$。因此 (8) 中二元多项式的系数唯一。低次数部分总次数更小，不能抵消 $c^T(c\tau+d)^{2+T}$。这证明最高权部分有恰好 $T$ 的准模深度，即变换式中 $c/(c\tau+d)$ 的最高次数恰为 $T$，即使允许其他权的项也无法缩小该深度。

### 5.4 只使用权和深度的维数代价

写 $k=2+2T$、$\partial=(2\pi\mathrm i)^{-1}d/d\tau$。全部权 $k$、深度至多 $T$ 的准模形式空间至少包含直和

$$
\bigoplus_{r=0}^{\lfloor T/2\rfloor}
\partial^r M_{k-2r}(\Gamma_1(N)).
$$

微分模变换式可见 $\partial^r f$ 最深项的系数为 $(2\pi\mathrm i)^{-r}m(m+1)\cdots(m+r-1)f$，其中 $m=k-2r>0$。故各项映射单射、不同深度相互独立。由第 4 节的次数和 Riemann–Roch，每个直和项的维数至少为 $\Omega(T B^2)$，全空间维数至少为 $\Omega(T^2B^2)$。

只按完整空间给出“前若干系数为零则恒零”的判据时，需要的系数个数至少是维数。上面的直接插值取 $T\asymp1+\sqrt{M/B}$，于是该代价至少为 $\Omega(BM)$。因此即便只看最高权的同权部分，依靠通用准模形式消失判据也无法与原定 $M$ 阶截断闭合。这个论证没有给实际斜向组合空间作维数下界，也不排除只检测指定尖点泛函的算法。

## 6. 任意线性标号格的最短原始壳

还可以放宽格和重排的选择。本节允许在同一层内任意混合余类坐标。代价是模特征结论需要一个额外条件，特征零不需要。这里只讨论正定、整值、无一次项的二次型。

取秩 $m$ 的格 $A$，正定整值二次型 $Q$，和满射

$$
\pi:A\longrightarrow G=(\mathbb Z/B\mathbb Z)^j,\qquad B\ge2,\quad j\ge1.
$$

称 $G$ 中加法阶为 $B$ 的向量为原始标号。等价地，向量的各坐标与 $B$ 的共同最大公因数为一。设

$$
R_0=\min_{\pi(v)\text{ 原始}} Q(v),\qquad
\mathcal S=\{v\in A:\pi(v)\text{ 原始},\ Q(v)=R_0\}.
$$

**引理 3。** 记 $\omega(B)$ 为不同素因子个数。无论 $A$ 和 $\pi$ 如何选择，均有

$$
1\le|\mathcal S|\le
C(B,m)=
4^m 2^{\omega(B)}B/\varphi(B).
\tag{9}
$$

奇数 $B$ 时，$4^m$ 可改为 $2^m$。

**证明。** 从 $G$ 到 $\mathbb Z/B\mathbb Z$ 的所有线性泛函中均匀取 $\ell$。对任一原始标号 $z$，$\ell(z)$ 均匀分布，因为从泛函的系数向量到取值的映射由 Bézout 恒等式满射。因此可固定一个 $\ell$，使 $\mathcal S$ 中至少 $\varphi(B)/B$ 比例的向量满足 $\ell(\pi(v))$ 可逆。

把这些向量按模 $4A$ 的剩余类分组。对每个奇素数 $l\mid B$，再按 $\ell(\pi(v))\bmod l$ 的中心代表正负分成两组。若同组中有不同的 $v,w$，则 $(v+w)/2$ 属于 $A$。它在每个奇素数处仍有非零的泛函值，因为两个同号中心代表之和绝对值介于一及 $l-1$ 之间。若 $2\mid B$，中点与 $v$ 模 $2A$ 同余，故泛函值仍为奇数。因此中点的标号原始。可是

$$
Q((v+w)/2)=R_0-Q(v-w)/4<R_0,
$$

矛盾。每组至多一个向量，得 (9)。若 $B$ 是奇数，开始时按模 $2A$ 分组就足够。$\square$

令 $L=\ker\pi$，$N$ 为 $L$ 的层，内积取平方范数 $2Q$。由整值性有 $A\subseteq L^\vee$，所以 $G=A/L$ 是判别群中的等方子群，且 $B\mid N$。写

$$
\theta_z=\sum_{\pi(v)=z}\mathfrak q^{Q(v)},\qquad
V_T=(\theta_{Tz})_{z\in G},\qquad T\in\mathrm{GL}_j(\mathbb Z/B\mathbb Z).
$$

**定理 4。** 按第 3 节允许独立变量的 $r$ 层，将其中 $V_{\mathbf t}$ 换成各层 $V_{T_i}$ 的乘积，允许对任意矩阵元组加权。设所用系数空间的支持并大小为 $R$，至少有一个向量的系数和非零，所得到的列族空间在 $\Gamma$ 下稳定。则在特征零或满足 $p\nmid N_i$ 且 $p\nmid|\mathcal S_i|$ 的模特征下，

$$
\boxed{\displaystyle
R[\mathrm{SL}_2(\mathbb Z)^r:\Gamma]\ge
\prod_{i=1}^r\left(
\frac{B_i^2}{|\mathcal S_i|}
\prod_{l\mid B_i,\ l\ \mathrm{prime}}(1-l^{-2})\right).
}
\tag{10}
$$

例如 $p\nmid N_i$ 且 $p>C(B_i,m_i)$ 足够。此处允许不同层的矩阵选择相关，不要求这些列族本身线性无关。

**证明。** 第 2 节的共轭公式适用于任意偶格。若秩为奇数，在 $S,T$ 的变换中固定半整权的平方根，Poisson 求和给出相同的 Fourier 矩阵乘非零公共标量。标量在共轭中消去，稳定子空间也不因改变整体标量而改变。模特征下只需在相应数域中取约化，因 $p\nmid N_i$，矩阵和逆矩阵都可约化。

因为 $T_i(c_i'e_1)=c_i'T_i(e_1)$，第 3 节的多元常数项论证仍然成立，故 $\Gamma\subset G_B$。令 $\Gamma'=\Gamma\cap G_N$，这次取 $\Delta$ 为 $\Gamma'$ 在 $\prod_i(\mathbb Z/B_i\mathbb Z)^\times$ 中的左上元像。因 $B_i\mid N_i$，单位约化映射仍满射，可按各素数幂分别提升再用 CRT。上面的指数比较给出

$$
[G_B:\Gamma]\ge\prod_i\varphi(B_i)/|\Delta|.
$$

在所有原始标号组成的笛卡尔积上，考察系数 $[\prod_i\mathfrak q_i^{R_{0,i}}]$。单个矩阵元组贡献的标号支持至多有 $\prod_i|\mathcal S_i|$ 个位置，且这些系数之和恰为 $\prod_i|\mathcal S_i|$，因为每个 $T_i$ 都置换原始标号。由特征条件和系数和条件，整个子空间在这些位置上的系数支持并集非空。由 (4) 以及 $T_i(a_i z_i)=a_i T_i(z_i)$，这个并集在 $\Delta$ 的标量作用下稳定。单位群在原始标号上作用自由，因此

$$
|\Delta|\le R\prod_i|\mathcal S_i|.
$$

相乘得 (10)。$\square$

主稿参数下每层若取 $m=O(\sqrt{n/\log n})$，$\log B\asymp\sqrt n$，则 $C(B,m)=B^{o(1)}$。这可由 $\varphi(B)\ge B/2^{\omega(B)}$ 及 $\omega(B)!\le B$ 直接得到。因此对这些秩的线性编码，只换用别的正定整数格、层内可逆矩阵和显式平均，仍不能令“重排个数乘模群指数”低于每层 $B^{2-o(1)}$。这里没有使用 $B$ 为素数或平方自由的条件。对很小的原特征，第一节具体格的单位轨道论证有比 (10) 更好的适用范围。
