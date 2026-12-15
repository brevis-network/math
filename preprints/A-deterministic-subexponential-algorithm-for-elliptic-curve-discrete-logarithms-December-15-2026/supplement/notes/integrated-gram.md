# 连续高斯分解与一般二次相位的 Gram 递归

这里给出 [整数盒二次求和](quadratic.md) 的一个更细时间界。连续分解、移动中心的部分 Poisson 求和、立方体上的矩递推及格基代价分别沿用 Kaiyi Zhang 的 *Deterministic discrete logarithms in finite fields via lattice Gaussian sums*，v2.2，第 5、6、7 节和附录 A。以下证明说明如何把这些方法用于含有自乘项和任意线性项的二次型。关键在于先选定每个积分组，再对该组的复数值做相位恢复。形成 Gram 元素的两份积分变量相互独立。

## 1. 结论与参数

令 $e(t)=\exp(2\pi\mathrm i t)$，$D,M\ge1$，$B\ge2$ 为整数。给定长度至多 $B$ 的整数区间 $I_1,\ldots,I_D$ 和次数至多二的 $Q\in\mathbb Q[X_1,\ldots,X_D]$，记输入总位长为 $N$。置

$$
\begin{aligned}
\beta&=\lceil\log_2(2B)\rceil,\qquad
\omega=\lceil\log_2(16+M+D+\beta)\rceil,\\
\lambda&=2^{16}\big(M+(D+1)(\beta+\omega+1)\big).
\end{aligned}
$$

**命题。** 在多带图灵机上，可以确定性地把

$$
\sum_{x\in\prod_i I_i} e(Q(x))
$$

算到复绝对误差 $2^{-M}$ 以内，所需位时间和工作位数分别至多

$$
2^{O(D)}
\big[(\beta+\log_2\lambda)(D+\lambda/D)\big]^D
(N+\lambda)^{O(1)},\qquad
(N+\lambda)^{O(1)}. \tag{1}
$$

特别地，设 $D=\Theta(\sqrt{n/\log n})$、$\log B=O(\sqrt{n\log n})$、$M=O(n)$、$N=n^{O(1)}$。此时 $\lambda=O(n)$，方括号内的两个因子各为 $O(\sqrt{n\log n})$，故位时间为 $n^{(1+o(1))D}$，工作位数为 $n^{O(1)}$。这里的 $B$ 指盒边长上界，可以是原数字进制的固定次幂乘以 $n$ 的固定次幂。

以下给出证明。对空盒返回零，其余情形把各区间平移至从零开始，同时平移 $Q$。常数取值留有余量，下面多次使用

$$
\log_2\lambda\le18+2\omega,\qquad
M+(D+1)(1+\beta+\log_2\lambda)<\lambda/10000. \tag{2}
$$

第一式由 $\lambda\le 2^{18}(16+M+D+\beta)^2$ 得到，第二式由 $\beta\ge2,\omega\ge5$ 及 $\lambda$ 的定义得到。

## 2. 积分的分组与统一截断

写 $G_{s,a}(x)=\exp(-\pi(x-a)^2/s^2)$，$\Phi(v)=\int_{-\infty}^v \exp(-\pi t^2)\,dt$。对任意实中心有

$$
\sum_{x\in\mathbb Z}G_{s,a}(x)\le 1+s. \tag{3}
$$

这是因为高斯的每个非空上水平区间的整数点数至多是长度加一。取半整数端点 $a,b=a+L$，使 $I=(a,b)\cap\mathbb Z$。令

$$
E_s(x)=\Phi((x-a)/s)-\Phi((x-b)/s),\quad
A=2^{\lceil(\log_2\lambda)/2\rceil},\quad
s_j=L2^{-j},\quad J=\lceil\log_2(2AL)\rceil .
$$

于是 $1/(8\sqrt\lambda)<s_J\le 1/(2A)$。由 $\Phi(-u)\le e^{-\pi u^2}/2$ 对 $u\ge0$ 成立，在整数点上有

$$
\|E_{s_J}-1_I\|_1\le
2\sum_{h\ge0} e^{-\pi(h+1/2)^2/s_J^2}
\le 8 e^{-\pi A^2}<2^{-\lambda}.
$$

逐轴替换指示函数，乘积的总误差至多 $D(B+1)^{D-1}2^{-\lambda}<2^{-M-5}$。

写 $E_{s_J}=E_L+\sum_{j=1}^J(E_{s_j}-E_{2s_j})$。以 $\epsilon_a=1,\epsilon_b=-1$ 表示端点符号。有

$$
\begin{aligned}
E_L(x)&=\int_0^1 G_{L,a+Lt}(x)\,dt,\\
E_s(x)-E_{2s}(x)&=
\sum_{c\in\{a,b\}}\sum_{\sigma=\pm1}
\frac{\epsilon_c\sigma}{\sqrt3}
\int_0^\infty\!\!\int_0^\infty
e^{-\pi(t+u)^2/3}G_{s,c+\sigma st}(x)\,dt\,du .
\end{aligned} \tag{4}
$$

事实上，归一化的高斯 $\rho_s=G_{s,0}/s$ 满足 $\rho_1*\rho_{\sqrt3}=\rho_2$。对正半轴指示函数 $H$，$\rho_1*H=\Phi$。于是 $\Phi(v)-\Phi(v/2)$ 是 $\rho_1$ 与 $H-\Phi(\cdot/\sqrt3)$ 的卷积。后一个函数除原点外为奇函数，在 $t>0$ 时等于 $3^{-1/2}\int_0^\infty e^{-\pi(t+u)^2/3}\,du$。分开正负半轴即得式 (4)。

每轴选择式 (4) 中的一项。第一行称为粗尺度项，第二行各个选定端点和符号的积分称为细尺度项。所有积分变量合成向量 $v$，维数 $r$ 满足 $D\le r\le2D$。保留粗尺度的区间 $[0,1]$。将细尺度的每个半轴等分为长 $\Delta=\lfloor\sqrt{\lambda/(2D)}\rfloor$ 的区间。对于每个所得矩形 $\mathcal R$，令 $H_{\mathcal R}$ 为其各轴上端点的向量，只保留

$$
\|H_{\mathcal R}\|^2\le1024\lambda. \tag{5}
$$

一次逐轴选择配上一个保留矩形构成一组。被丢弃矩形内每个点均满足 $\|v\|>31\sqrt\lambda$。把所有绝对积分权重乘以 $\exp(\pi\|v\|^2/6)$ 后，粗尺度的质量小于二，每个细尺度选择的质量至多

$$
3^{-1/2}\int_{t,u\ge0}e^{-\pi(t+u)^2/6}\,dt\,du
=\sqrt3/\pi<1.
$$

记 $J_{\max}=\lceil\log_2(2AB)\rceil$。由式 (3)，全部积分绝对收敛，可交换积分和求和。省略矩形的总误差至多

$$
(1+B)^D(2+4J_{\max})^D e^{-961\pi\lambda/6}<2^{-M-5}.
$$

细尺度的上端点为 $j_i\Delta$，$j_i\ge1$。由 $\Delta^2>\lambda/(8D)$ 得 $\sum_i j_i^2<8192D$，故 $\sum_i j_i\le128D$。对至多 $2D$ 个非负整数，这一和约束的解数至多 $\binom{130D}{2D}<2^{16D}$，可用逐坐标枚举及平方预算检查。可行前缀也服从同一计数界。总组数至多

$$
G=2^{16D}(1+4J_{\max})^D
=2^{O(D)}(\beta+\log_2\lambda)^D. \tag{6}
$$

逐组顺序计算，不存储组表。

## 3. 单组的奇偶分解和相位恢复

固定一组。记 $S$ 为有理宽度对角阵，$a_0$ 为选定的端点中心向量。对粗尺度轴置 $\zeta_i(v)=t_i$，对细尺度轴置 $\zeta_i(v)=\sigma_i t_i$。记细尺度轴的下标集为 $\mathcal F$，$f_0=|\mathcal F|$，置

$$
L(v)=\sum_{i\in\mathcal F}\frac{(t_i+u_i)^2}{3},\qquad
d\mu(v)=\epsilon\,3^{-f_0/2} e^{-\pi L(v)}\,dv ,
$$

其中 $\epsilon$ 为式 (4) 的符号之积。该组总变差 $\int_{\mathcal R}|d\mu|\le1$。待计算的是

$$
A(S,a_0,Q)=\int_{\mathcal R}\sum_{z\in\mathbb Z^D}
e^{-\pi\|S^{-1}(z-a_0)-\zeta(v)\|^2}e(Q(z))\,d\mu(v). \tag{7}
$$

组的初始绝对精度取 $m_0=M+\lceil\log_2G\rceil+6$ 位。若最大宽度大于一，按 $z=2x+\varepsilon$ 分成 $J_0=2^D$ 个子和 $A_\varepsilon$，其参数为

$$
S/2,\qquad a_{\varepsilon,0}=(a_0-\varepsilon)/2,\qquad Q_\varepsilon(x)=Q(2x+\varepsilon).
$$

$\mathcal R,\mu,\zeta$ 在递归中保持不变。设本层精度为 $m$，$\delta=2^{-m}$，$\tau=\delta/(16J_0)$。把 $G_{\varepsilon\eta}=A_\varepsilon\overline{A_\eta}$ 计算到绝对误差 $\tau^2/4$。在近似对角元中选择实部最大的下标 $*$，相等时采用固定顺序。若最大值不超过 $4\tau^2$，则每个子和的模小于 $3\tau$，可以返回零。否则 $|A_*|>\tau$ 且每个 $|A_\varepsilon|\le2|A_*|$。只递归计算 $A_*$ 到绝对误差 $\tau/4$。对各行有

$$
\left|\frac{\widehat G_{\varepsilon *}}{\overline{\widehat A_*}}-A_\varepsilon\right|
\le\frac{\tau^2/4+2|A_*|\tau/4}{|A_*|-\tau/4}\le\tau.
$$

先扫描对角线，子调用返回后重新扫描选定列，精确累加二进有理近似，再除一次并以绝对误差 $\delta/4$ 舍入。这样总误差小于 $\delta$。递归深度至多 $K=\lceil\log_2 B\rceil$，每次递归精度增加 $D+6$ 位。由式 (2)、(6)，全部所需的 Gram 精度

$$
2m+2D+10\le 2(m_0+(D+6)K)+2D+10<\lambda. \tag{8}
$$

每层只调用一个子问题，计算 Gram 元素的双倍精度只在当前层使用。

**两份独立的积分。** 写 $Q_\varepsilon(x)=4x^\top Cx+b_\varepsilon^\top x+c_\varepsilon$，其中 $C=C^\top$ 是当前 $Q$ 的二次部分。计算 $G_{\varepsilon\eta}$ 时，分别用 $v,v'$ 对两份积分取值，记 $a_\varepsilon(v)=a_{\varepsilon,0}+(S/2)\zeta(v)$。设 $u=x+y,\ w=x-y$，则 $u\equiv w\bmod2$。以 $2^{-D}\sum_{\rho\in\{0,1\}^D}e(\rho^\top(u-w)/2)$ 展开奇偶条件。令

$$
R=S/\sqrt2,\qquad
a=a_\varepsilon(v)+a_\eta(v'),\qquad b=a_\varepsilon(v)-a_\eta(v').
$$

于是 Gram 元素是 $2^D$ 个积分的平均，每个积分对 $d\mu(v)d\mu(v')$ 积分，内层和为

$$
\sum_{u,w\in\mathbb Z^D}
e^{-\pi(\|R^{-1}(u-a)\|^2+\|R^{-1}(w-b)\|^2)}
e(u^\top A w+f^\top u+g^\top w+c). \tag{9}
$$

这里 $A=4C$，$f=(b_\varepsilon-b_\eta+\rho)/2$，$g=(b_\varepsilon+b_\eta-\rho)/2$，$c=c_\varepsilon-c_\eta$。这些相位系数可以先逐一模一。它们和宽度都与 $v,v'$ 无关。令 $a^0,b^0$ 为 $\zeta(v)=\zeta(v')=0$ 所得的参考中心，即使参考点在积分矩形以外也可使用。写

$$
a=a^0+R\alpha_1,\quad b=b^0+R\beta_2,\quad
\alpha_1=\frac{\zeta(v)+\zeta(v')}{\sqrt2},\quad
\beta_2=\frac{\zeta(v)-\zeta(v')}{\sqrt2}.
$$

取 $\alpha=(\alpha_1,0)$，$\gamma=(0,\beta_2)$。式 (5) 给出

$$
\|\alpha\|^2+\|\gamma\|^2=\|\zeta(v)\|^2+\|\zeta(v')\|^2\le2048\lambda. \tag{10}
$$

## 4. 移动中心的格和与相位抵消

对式 (9) 中的 $w$ 用傅里叶核 $e(-\langle x,y\rangle)$ 作 Poisson 求和。记 $s=2D$，

$$
F=\begin{pmatrix}R^{-1}&0\\-RA^\top&R\end{pmatrix},\quad
\Lambda=F\mathbb Z^s,\quad
h=\binom{-R^{-1}a}{-Rg},\quad
\xi=\binom{Rf}{-R^{-1}b}.
$$

所得为 $e(c+f^\top a)\det R$ 乘以 $\sum_{y\in\Lambda+h} e^{-\pi\|y\|^2}e(\langle\xi,y\rangle)$。例如第二块的实高斯坐标为 $R(k-A^\top u-g)$，平移对应的相位为 $-\langle b,k-A^\top u-g\rangle$。取 $\Lambda$ 的一组基 $b_1,\ldots,b_s$ 和一个分界 $k$，令 $L_0$ 为前 $k$ 列生成的子格，$P$ 为到其张成空间的正交投影，$P^\perp=1-P$。对每个陪集沿 $L_0$ 再作 Poisson 求和。以 $t=h+\sum_{i>k}z_i b_i$ 和 $w^*\in L_0^*$ 为求和指标，式 (9) 等于

$$
\frac{\det R}{\operatorname{vol} L_0}\sum_{t,w^*}
e^{-\pi(\|P^\perp t\|^2+\|w^*-P\xi\|^2)}
e\big(c+f^\top a+\langle\xi,P^\perp t\rangle+\langle w^*,Pt\rangle\big).
\tag{11}
$$

对偶格在该子空间内取，零维体积取一。第二次的平移相位来自 $Pt+L_0$。实高斯自变量构成 $(P^\perp\Lambda)\oplus L_0^*$ 的平移。两次公式及绝对收敛性也见 [二次求和笔记第 3 节](quadratic.md)。

加上标 $0$ 表示使用参考中心。固定整数后缀及对偶向量，置

$$
X_0=P^\perp t^0,\qquad Y_0=w^*-P\xi^0,\qquad
\phi_0=c+f^\top a^0+\langle\xi^0,X_0\rangle+\langle w^*,Pt^0\rangle.
$$

于是 $t=t^0-\alpha$，$\xi=\xi^0-\gamma$。实高斯向量变为 $(X_0-P^\perp\alpha,Y_0+P\gamma)$。相位的变化量为

$$
\delta\phi=-\langle\gamma,X_0\rangle-\langle Y_0,\alpha\rangle+
\langle\gamma,P^\perp\alpha\rangle. \tag{12}
$$

这里要保留外部相位 $f^\top a$。它的变化量 $f^\top R\alpha_1=\langle\xi^0,\alpha\rangle$ 与 $-\langle\xi^0,P^\perp\alpha\rangle-\langle w^*,P\alpha\rangle$ 合并成 $-\langle Y_0,\alpha\rangle$。因此，即使参考频率和线性项很大，积分内的相位变化也只取决于高斯坐标和式 (10) 的位移。格基、参考平移和参考频率都属于 $(1/\sqrt2)\mathbb Q^s$。移动平移及频率是积分变量的仿射函数，系数也属于该向量空间。正交投影为有理矩阵，式 (12) 是有理二次多项式。$\phi_0$ 可精确模一。

## 5. 切分子格和统一的位长

这一节给出参考稿引理 6.1 与附录 A 所用的估计。对任意一组列基 $C$ 写 $C^\vee=C(C^\top C)^{-1}$，记 $J_t$ 为反转 $t$ 列次序的置换阵，$C^\vee J_t$ 为反序对偶基。若原正交长度为 $g_1,\ldots,g_t$，反序对偶长度为 $g_t^{-1},\ldots,g_1^{-1}$，直接对上三角分解取逆转置并反序即得。

### 5.1 单次 HKZ 约化

对秩 $s$、输入总位长 $l$ 的有理基，包含整数基变换在内的 HKZ 约化可用 $2^{O(s)}s^{s/2}l^{O(1)}$ 位时间和 $l^{O(1)}$ 工作位。全局比例 $1/\sqrt2$ 暂时去掉。这里 HKZ 要求基经过大小约化，且每列投影掉之前各列后都是相应投影格的最短非零向量。对其正交长度中从 $i$ 开始的任意连续 $j$ 项，

$$
g_i^j\le j^{j/2}\prod_{a=i}^{i+j-1}g_a. \tag{13}
$$

投影后这 $j$ 列生成的子格最短长度是 $g_i$。边长 $g_i/\sqrt j$ 的开立方体中没有两个不同点模该格同余，其体积至多是子格体积，得到式 (13)。

秩一直接返回，秩二用下述二维约化。更高秩先用参数 $3/4$ 的 LLL，沿用 [二次求和笔记第 5 节](quadratic.md) 的整数行列式势及位长论证。初始首长 $h_1\le2^{(s-1)/2}\lambda_1$，其中 $\lambda_1$ 为当前格的最短非零长度。对投影掉首列的后缀递归做 HKZ，提升整数变换并沿首列大小约化。若第二列的长度至少是 $\sqrt{3/4}\,h_1$，则第二正交长度 $h_2\ge h_1/\sqrt2$，进入枚举。否则对前两列完成二维约化，再递归约化新后缀并检测。

二维约化使用 LLL 的交换参数一。第二列大小约化后若短于首列便交换。若有一次交换前 $3\|b_1\|^2/4\le\|b_2\|^2<\|b_1\|^2$，由 $2|\langle b_1,b_2\rangle|\le\|b_1\|^2$，交换后的最近整数乘子只能是 $0,\pm1$。$b_1$ 及 $b_1\pm b_2$ 均不短于 $b_2$，故这次是最后一次交换。其余交换的势均按 $3/4$ 衰减，位代价为多项式。终止时第二正交长度至少是 $\sqrt3\,h_1/2$。若第二系数绝对值至少为二，正交分量已超过 $h_1$。第二系数为 $\pm1$ 时，大小约化已使该向量尽量短。故首列确为二维格的最短向量。

每次检测失败时，原首列并非全格最短，某最短向量的非零投影给出 $h_2\le\lambda_1$。对约化后的二维基用式 (13)，新首长 $h_1'$ 满足

$$
\frac{h_1'}{\lambda_1}\le\frac{\sqrt{2h_1h_2}}{\lambda_1}
\le\sqrt{2h_1/\lambda_1}.
$$

每次失败还使首长至少按 $\sqrt{3/4}$ 的因子缩短。故失败 $j$ 次后首长与 $\lambda_1$ 之比的二进对数至多 $1+s/2^{j+1}$，失败总次数为 $O(\log(s+1))$。

检测成功后在半径 $h_1$ 内从最后一列向前枚举，保留最短非零向量，平局优先原首列。对缩放的后缀正交长度 $w_i=\sqrt2\,h_i/h_1$，有 $w_2\ge1$。从每个 $w_i\ge1$ 开启一段，直到下一个此类位置之前。段长 $j$、首项 $w$ 时，式 (13) 给出该段 $\prod\max(1,1/w_i)=w/\prod w_i\le j^{j/2}$。每个坐标在后续系数固定时至多有 $1+2h_1/h_i$ 种延伸，连同内部节点共至多 $3(s+1)(1+2\sqrt2)^{s-1}s^{(s-1)/2}$ 个节点。此时相邻正交长度满足 $h_{i+1}^2\ge h_i^2/2$，故枚举系数满足 $|z_i|\le 2^{s/2}+\sum_{j>i}|z_j|/2$，只有 $O(s)$ 位。

若首列已经最短则完成，否则最短向量的系数互素，用逐对扩展欧几里得变换使其成为首列，做 LLL 后再递归一次投影后缀。最短首列不会被 LLL 交换。沿用固定前缀及原格整数提升时的统一位长界，唯一的变动是失败后做二维约化。这时第二正交长度变为 $h'_2=h_1h_2/h'_1\le h_1$，因为 $h_2\le\lambda_1\le h'_1$。其余正交长度不变。每次二维大小约化均缩短或保持该列长度，交换也保持两列最大长度。故仍可按原始最大列范数 $V$ 对所有递归入口的提升给出 $O(\sqrt{s+1}\,2^{s/2}V)$ 的统一界。具体地，每个投影格由原始列的投影生成，最短长度至多 $V$，LLL 或 HKZ 输出的各正交长度至多 $2^{s/2}V$。沿已固定前缀大小约化后，用原始基左逆控制整数坐标，从这些提升一次投影掉固定前缀即可重建递归输入。由子式界，所有调用共用 $l^{O(1)}$ 的位长上界。

除去统一的多项式因子，代价满足 $T_s\le C\log_2(s+1)T_{s-1}+C^s s^{s/2}$。由 $\log_2(s+1)=O(\sqrt s)$ 归纳即得所需界。枚举和递归只存当前路径。

### 5.2 交替约化原格和对偶格

希望式 (11) 中实高斯自变量的正交长度表是若干段的拼接。每段都应来自 HKZ 基，且段内每个前缀的长度乘积至少为一。对当前秩 $r_0$ 的格做 HKZ，令 $t$ 为 $p_i=\prod_{j=1}^i g_j$ 在 $0\le i\le r_0$ 上第一次取最小值的位置，$p_0=1$。用有理平方比较。若 $t=0$，直接返回当前基及分界零。否则对前 $t$ 列的反序对偶基递归执行同一过程，得到基 $C'$ 和分界 $j$。将原前 $t$ 列换成 $(C')^\vee J_t$，返回分界 $k=t-j$。

反序对偶这一步在基变换下保持整可逆性。返回时投影后缀的长度表由递归中的反序对偶前缀长度和原来的 $g_{t+1},\dots,g_{r_0}$ 拼接而成，最后这一段的前缀积为 $p_{t+i}/p_t\ge1$。返回的反序对偶前缀长度就是递归的投影后缀长度。由归纳得到所需两张长度表。若 $t>0$，有 $p_t<1$，下一层的格体积为 $1/p_t>1$。因此从第二层起每次继续调用都严格降秩，至多做 $s+1$ 次 HKZ。

**相继投影的表示。** 递归中始终保存原格的一组完整基和一段连续的活动列。把活动列投影掉其左边的所有列，记所得为 $C$。当前输入交替为 $C$ 或 $C^\vee J_{r_0}$。

* 对 $C$ 的规约输出 $CU$ 时，给完整基中活动列右乘 $U$，保留前 $t$ 列为下轮活动列。
* 对反序对偶的规约输出 $A=C^\vee U$ 时，把反序矩阵并入 $U$。给活动列右乘 $U^{-\top}J_{r_0}$，得到投影基 $E=A^\vee J_{r_0}$。下轮保留最后 $t$ 列。若 $A_1$ 为 $A$ 的前 $t$ 列，则 $A_1^\top E=(0,J_t)$，因而投影掉 $E$ 的前 $r_0-t$ 列后，剩余部分正是 $A_1^\vee J_t$。

为核查整数变换的位长，令

$$
W=64(D+1)\lambda\,2^K B .
$$

由 $S$ 的对角元介于 $(8\sqrt\lambda\,2^K)^{-1}$ 与 $B$ 之间，$A$ 在式 (9) 中已按项模一，得 $\|F\|_2,\|F^{-1}\|_2,\|R\|_2\le W$。这里 $F^{-1}$ 的两行块为 $(R,0)$ 和 $(A^\top R,R^{-1})$。初始正交长度在 $[1/W,W]$ 内。若一轮开始时正交长度在 $[1/H,H]$ 内，大小约化后列长至多 $\sqrt s H$，故所有 HKZ 输出长度至多 $\sqrt s H$，首长至少 $1/H$。HKZ 内 $g_{i+1}^2\ge3g_i^2/4$，故所有长度及倒数至多 $2^s H$。经过至多 $s+1$ 轮，共同上界为 $H_*=2^{s(s+1)}W$。

在正交坐标下，大小约化的基等于正交长度对角阵乘以单位上三角矩阵，非对角元素的模至多 $1/2$。后者及其逆的范数至多 $(s+1)^s$，由有限几何级数即得。这也控制每个前缀及其反序对偶的算子范数与张成空间内的逆范数。故每轮输入和输出确定的整可逆变换及其逆范数至多 $(H_*(s+1)^s)^2$。完整基只累乘 $s+1$ 个这种整数矩阵的分块扩张，位长为多项式。每轮从完整基重新作一次正交投影和至多一次对偶化，子式界就给出有理位长的统一多项式上界。这样不会沿递归层数反复复合分母估计。

## 6. 同一双线性和的所有积分点共享一次枚举

令 $h_i$ 为第 5 节构造的投影后缀和反序对偶前缀的正交长度拼接。对于 $\theta\ge\sqrt s$，

$$
\prod_{i=1}^s\max(1,\theta/h_i)\le\theta^s,\qquad
\prod_{i=1}^s(1+\theta/h_i)\le(2\theta)^s . \tag{14}
$$

在每个 HKZ 段中，开头所有连续的 $h_i\le\theta$ 的乘积至少为一。余下部分从每个 $h_i>\theta$ 处开启一块。若一块 $\mathcal J$ 长 $j$，首项为 $h$，则由式 (13) 这一块贡献

$$
\frac{\theta^{j-1}h}{\prod_{i\in\mathcal J}h_i}
\le j^{j/2}(\theta/h)^{j-1}\le\theta^j.
$$

对每个式 (9) 使用同一个参考半径 $U=128\sqrt\lambda$，只枚举满足

$$
\|X_0\|^2+\|Y_0\|^2\le U^2 \tag{15}
$$

的后缀系数和对偶格系数。每个积分点共用这张枚举树。由式 (10)，省略点的实际高斯向量长于 $64\sqrt\lambda$。保留一半高斯指数作尾界，另一半用式 (3) 从最早的系数依次求和，删掉的绝对质量至多

$$
e^{-2048\pi\lambda}\prod_i(1+\sqrt2/h_i)
\le e^{-2048\pi\lambda}(2\sqrt s)^s .
$$

前缀列是 $F$ 乘独立整数列，后者体积由非零整数子式至少为一。故 $\operatorname{vol} L_0\ge W^{-k}$。放大因子 $\det R/\operatorname{vol} L_0\le W^{D+k}<2^\lambda$，且两份积分的总变差至多一。积分后的截断误差小于 $2^{-10\lambda}$。

取 $\theta=\max(\sqrt s,U/\sqrt s)$。自最后一个整数系数向前枚举，任一固定层的节点对应于剩余后缀在投影中的长度 $u\le U$。用 $e^{\pi s}e^{-\pi u^2/\theta^2}$ 上界其指示函数，再用式 (3) 对所有后缀整数系数求和。由式 (14)，整个树的节点数至多

$$
(s+1)e^{\pi s}(2\theta)^s
\le 2^{O(D)}(D+\lambda/D)^D . \tag{16}
$$

这里用到 $s=2D$。该界同时涵盖每个内部节点的一次判空，以及第 5 节的 $2^{O(s)}s^{s/2}$ 代价。各次有理平方比较和区间端点的整数平方根运算只涉及多项式位长。事实上正交长度平方及倒数受子式界控制，后向代入使每个整数系数至多是 $2^{(N+\lambda)^{O(1)}}$ 乘以一加其后全部系数绝对值之和。迭代 $s$ 次后位长仍为多项式。

**保留复相位的递归底层。** 当式 (7) 的最大宽度至多一时，直接枚举 $\|S^{-1}(z-a_0)\|\le U$ 内的整数点。各轴区间至多有 $1+2U$ 个整数，故节点数在式 (16) 的量级以内，因为 $D+\lambda/D\ge2\sqrt\lambda$。由式 (5)，位移长至多 $32\sqrt\lambda$。删去的质量至多 $e^{-2048\pi\lambda}(1+\sqrt2)^D$。对保留的每个 $z$，计算

$$
e(Q(z))\int_{\mathcal R}
e^{-\pi\|S^{-1}(z-a_0)-\zeta(v)\|^2}\,d\mu(v). \tag{17}
$$

此处 $Q(z)$ 精确模一。这个复数和给出上层相位恢复所用的实际子和。

## 7. 每个枚举点上的积分

把 $\mathcal R\times\mathcal R$ 用有理仿射映射参数化为 $[0,1]^m$，其中 $m=2r\le4D$。式 (11) 中一个保留点的积分为

$$
C_0\int_{[0,1]^m} e^{\pi q(x)}\,dx,\qquad
C_0=\frac{\det R\,\operatorname{vol}(\mathcal R)^2}
{3^{f_0}\operatorname{vol}L_0}\,e(\phi_0),
$$

$$
q(x)=-\|X_0-P^\perp\alpha\|^2-\|Y_0+P\gamma\|^2
-L(v)-L(v')+2\mathrm i\delta\phi . \tag{18}
$$

两份积分的符号相乘为一。式 (17) 则取 $m=r$，

$$
C_0=\epsilon\,3^{-f_0/2}\operatorname{vol}(\mathcal R)e(Q(z)),\qquad
q(x)=-\|S^{-1}(z-a_0)-\zeta(v)\|^2-L(v).
$$

两种情形都满足 $q\in\mathbb Q(\mathrm i)[x]$，次数至多二，系数位长为 $(N+\lambda)^{O(1)}$。由式 (5)、(10)、(12)、(15)，在整个立方体上

$$
\Re q\le0,\qquad
|q|\le\big((128+46)^2+4096/3+2(128\cdot46+1024)\big)\lambda
<2^{16}\lambda. \tag{19}
$$

此外 $|C_0|\le W^{3D}\lambda^{2D}<2^\lambda$，式 (16) 左侧的显式节点界和底层的 $(D+1)(1+2U)^D$ 均小于 $2^\lambda$。这些较宽松的指数界直接来自式 (2)。

取正二进有理数 $\pi'<4$ 和复二进有理数 $C_0'$，使其与 $\pi,C_0$ 的绝对误差均至多 $2^{-32\lambda}$。有理数平方根用二分法，相位先精确模一再用 Taylor 级数，$\pi$ 可用 Machin 公式计算。乘法前多保留 $2\lambda+10$ 个小数位足以吸收 $C_0$ 的大小。令 $p=\pi' q$，$T=2^{22}\lambda$，$\mathcal E_T(z)=\sum_{j=0}^T z^j/j!$。由于 $\Re q\le0$，沿 $\pi q$ 与 $\pi' q$ 间的线段及从零到 $p$ 的线段，指数函数的模都至多一。于是

$$
|e^{\pi q}-e^p|\le 2^{16}\lambda\,2^{-32\lambda},\qquad
|e^p-\mathcal E_T(p)|
\le \frac{|p|^{T+1}}{(T+1)!}\le 2^{-T}.
$$

特别地 $|\mathcal E_T(p)|\le2$。以下说明其立方体积分能在 $2^{O(m)}(N+\lambda)^{O(1)}$ 位时间、$(N+\lambda)^{O(1)}$ 工作位内精确算出。这里采用参考稿引理 7.1 的面递推，包括奇异二次型的情形。

### 7.1 面的矩递推

在一个有 $l$ 个自由坐标的面 $F$ 上，直接把固定坐标的零或一代入 $p$，写作 $p_F(x)=x^\top A x+b^\top x+c$，$A=A^\top$。这里用双线性转置，不作复共轭。记

$$
I_j(F)=\int_{[0,1]^l}\frac{p_F(x)^j}{j!}\,dx,\quad I_{-1}=0,\qquad
M_j(F)=\int_{[0,1]^l}x\frac{p_F(x)^j}{j!}\,dx,\quad M_{-1}=0.
$$

$I_{j,+},I_{j,-}$ 为再将一个自由坐标固定为一、零所得到的 $l$ 维矩向量。顶点直接用 $p_F^j/j!$。对 $l>0$ 分两种情形。

若 $b$ 属于 $A$ 的像，解 $2Az=b$。对 $p_F^j/j!$ 的梯度和 $xp_F^j/j!$ 的散度积分，得到

$$
\begin{aligned}
I_{j,+}-I_{j,-}&=2AM_{j-1}+bI_{j-1},\\
\boldsymbol 1^\top I_{j,+}&=(l+2j)I_j-b^\top M_{j-1}-2c I_{j-1}.
\end{aligned}
$$

消去 $M_{j-1}$ 后有

$$
(l+2j)I_j=\boldsymbol 1^\top I_{j,+}
+z^\top(I_{j,+}-I_{j,-})+(2c-z^\top b)I_{j-1}. \tag{20}
$$

若 $b$ 不属于 $A$ 的像，则 $\ker A$ 的双线性正交补等于 $\operatorname{im} A^\top=\operatorname{im} A$。可解出 $Ad=0,\ b^\top d=1$。沿 $d$ 对 $p_F^{j+1}/(j+1)!$ 求导后积分给出

$$
I_j=d^\top(I_{j+1,+}-I_{j+1,-}). \tag{21}
$$

式 (20)、(21) 对 $j=0$ 也成立。线性系统按固定主元顺序消元，自由变量置零。

### 7.2 路径求和与有界分母

用向量 $I(F)$ 保存 $0\le j\le T+m-l$ 的矩，子面的长度刚好覆盖式 (21) 多需的一阶。令 $\mathcal C(F)$ 是 $F$ 的所有余维一子面构成的集合。式 (20) 按 $j$ 前代，或直接用式 (21)，可得

$$
I(F)=\sum_{G\in\mathcal C(F)} T_{F,G}I(G).
$$

单个边矩阵的边长至多 $T+m+1$，由子式界及式 (20) 中多项式长度的标量递推，可在多项式位时间内准确构造。具体地，固定面后各步只涉及固定的 $z,b,c$ 和整数 $l+2j$ 的分母，沿任一路径至多各取 $T+m+1$ 次，取它们的共同幂积即可统一清分母。

若 $G\subseteq F$，令 $\mathcal P(F,G)$ 为沿所有从 $F$ 到 $G$ 的逐次降维路径的边矩阵有序积之和。维数差 $a=0,1$ 时分别取单位阵和边矩阵。其余情形中，每条路径在 $\lfloor a/2\rfloor$ 步后经过唯一一个中间面 $H$，因而

$$
\mathcal P(F,G)=\sum_H \mathcal P(F,H)\mathcal P(H,G).
$$

可选 $H$ 只有 $\binom a{\lfloor a/2\rfloor}$ 个，因为固定值已由 $G$ 确定。顺序计算两项子调用，深度 $O(\log(m+1))$，每条递归分支的维数差之和为 $O(m)$，合计 $2^{O(m)}$ 次矩阵运算。对 $2^m$ 个顶点分别计算从立方体到该顶点的路径矩阵并乘以顶点向量，累加后只取最初的 $T+1$ 个矩之和。

相加的不同路径可能有不同的有理分母。为控制工作位，先顺序扫过 $3^m$ 个面，求所有边矩阵和顶点向量的实部、虚部在既约分母中的最大二进赋值 $h$。给每个边矩阵和每个顶点向量都乘上 $2^h$，此后各分母为奇数。设 $D_{\mathrm{in}}$ 为 $p$ 的所有实、虚系数的正公分母。由于 $\mathcal E_T(p)$ 的次数至多 $2T$，逐个单项式积分可知

$$
D_0=D_{\mathrm{in}}^T\, T!\,((2T+1)!)^m
$$

能清掉最终积分的全部分母。这里只用到这个界。取 $K_0=h(m+1)+\lceil\log_2 D_0\rceil+4$，在 $(\mathbb Z/2^{K_0}\mathbb Z)[\mathrm i]$ 中对缩放后的数据执行上述分治。每条完整路径含 $m$ 条边和一个顶点向量，总缩放因子相同。乘回 $D_0$ 后，实部、虚部对应的整数绝对值都至多 $2D_0\,2^{h(m+1)}<2^{K_0-1}$。取中心代表再除以 $D_0\,2^{h(m+1)}$ 即得到准确的复有理积分。模数位长和矩阵边长均为多项式，同时只保存一条递归路径及相应矩阵。

## 8. 误差与总位时间

逐点将上述精确积分乘 $C'_0$，再把实部、虚部舍入到 $16\lambda$ 个二进小数位。由式 (19) 和 Taylor 余项，单点误差至多

$$
2^{-16\lambda}+2\cdot2^{-32\lambda}
+2^\lambda(2^{16}\lambda\,2^{-32\lambda}+2^{-T})<2^{-14\lambda}.
$$

在统一二进网格上精确累加，每个格和或底层复数和的点数小于 $2^\lambda$，每项的模至多 $2^\lambda+1$。再计入空间截断，总误差小于 $2^{-8\lambda}$。奇偶字符的平均不放大绝对误差，故满足式 (8) 及底层精度。按第 3 节递归，每一组误差至多 $2^{-m_0}$。组间精确累加，总误差连同平滑和矩形截断小于 $2^{-M-1}$，最后可再以 $2^{-M-1}$ 的绝对误差舍入。

每组每层只需扫描一条 Gram 对角线和一列，每个元素只平均 $2^D$ 个带两个独立积分的双线性和。每次约化和枚举按式 (16) 计费，叶上的积分只多 $2^{O(D)}(N+\lambda)^{O(1)}$ 的因子。组数由式 (6) 控制，递归只有一条分支，深度至多 $K$。因此总时间为式 (1)。各层有理输入可以从原数据和已选奇偶剩余类直接重建。递归栈、格枚举路径、矩阵分治路径及定点累加器均可顺序复用多项式工作位。这就证明了命题。
