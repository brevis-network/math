# 用 Tate 曲线的形式展开同时处理多个椭圆网因子

> 这里保留的是双参数的推导。主稿第 4、5 节选用单个形式参数，同时处理退化及域生成元，证明细节以主稿为准。

## 1. 命题和所需的代数输入

设 $E/\mathbb F_q$ 为光滑长 Weierstrass 曲线，$q=p^m$，域的表示为 $\mathbb F_p[T]/(f)$。设 $P_1,\ldots,P_d$ 是仿射点，横坐标两两不同。使用 $W_{2e_i}=2y_i+a_1x_i+a_3$ 的网函数符号。写

$$
C_{b,v}=W_{bv}/W_v,\qquad b\ge1.
$$

这里的商在通用曲线上先作正则延拓，再代入各点。单独规定 $C_{b,0}=b$。若 $v\ne0$ 且特殊化后 $W_v=0$，须用延拓值，不能把这个值也一律设为 $b$。

考虑一个 $k$ 维有限整数盒 $\mathcal B$ 上的和

$$
S=\sum_{x\in\mathcal B}
\prod_{\alpha=1}^{h_0} W_{v_\alpha(x)}
\prod_{\beta=1}^{h_1} C_{b_\beta,w_\beta(x)}
\prod_{j=1}^{a} c_j^{Q_j(x)}.
\tag{1}
$$

网指标都是整仿射函数，$\ell^1$ 范数至多 $H\ge1$，$1\le b_\beta\le B$，$c_j\in\mathbb F_q^\times$。$Q_j$ 为整数值的至多二次有理多项式，$|Q_j(x)|\le J_j$。各上界取整数。记 $J=\sum J_j$，$h=h_0+h_1$，$n$ 为输入总位数，包含盒、仿射函数和权的描述。各 $b_\beta$ 在同一个盒上固定。空盒直接返回零，以下假定 $\mathcal B$ 非空且 $d\ge1$。

**命题。** 在下述清分母条件下，计算 (1) 可归约为至多

$$
2^d\,4^{h_1}\operatorname{poly}(n,d,h,H,B,J)
$$

个有理二次相位的复指数和，附加位运算量也受此界控制。每个新整数盒的维数至多 $k+h_0+3h_1$，各新增边长为 $\operatorname{poly}(n,d,h,H,B,J)$。相位的系数位长和所需绝对精度的位数均为 $\operatorname{poly}(n+\log(2+d+h+H+B+J))$。这里多项式的次数与维数无关。特别地，若 $k,d,h=O(\sqrt{N/\log N})$、$n=N^{O(1)}$、$H+B+J=\exp(O(\sqrt{N\log N}))$，则维数仍为 $O(\sqrt{N/\log N})$，所需精度位数为 $N^{O(1)}$。

**清分母条件。** 记

$$
\begin{aligned}
L_i&=a_1x_i+a_3,\qquad M_i=x_i^3+a_2x_i^2+a_4x_i+a_6,\\
D&=\prod_i(L_i^2+4M_i)\prod_{i<j}(x_j-x_i).
\end{aligned}
$$

为使用这个 $D$，再假设 $[2]P_i\ne O$。设有统一整数 $e\ge0$，使得 (1) 中每一项的网因子乘积乘 $D^e$ 后属于整系数通用环

$$
\mathbb Z[a_1,a_2,a_3,a_4,a_6,x_1,\ldots,x_d,Y_1,\ldots,Y_d]/
(Y_i^2+L_iY_i-M_i)_{1\le i\le d}.
\tag{2}
$$

在基 $Y_I=\prod_{i\in I}Y_i$ 上约化后，设系数多项式总次数不超过 $L$，系数绝对值之和不超过 $2^A$。要求 $e,L,A$ 有已知的 $\operatorname{poly}(d,h,H,B)$ 上界。由[合流行列式的清分母估计，§3.3](net-lift.md)和[网函数商的正则延拓，引理 3](net-quotient.md)，一组可用的取值为

$$
e=h_0 H^2+(H+2)^2\sum_{\beta=1}^{h_1} b_\beta^2,\qquad
L=40d^2e,\qquad A=384d^2e.
$$

具体地，在上述两节以 $8$ 为底的通用环加权范数下，约化不增加范数或加权次数，乘积的范数至多 $8^{128d^2e}$，加权次数至多 $40d^2e$。第 7 节给出只需横坐标差积作分母的界，允许去掉 $D$ 中的第一组因子及非二扭条件。下文的退化和重构对两种 $D$ 均适用。这里不需要在通用环中展开或列出系数。

## 2. 连接给定曲线与一个有理结点

有限域中的输入元素取次数小于 $m$、系数在 $[0,p)$ 的整数多项式代表，以波浪号表示。取递增的前 $d$ 个素数 $\lambda_i$，令

$$
u_i=\frac{\lambda_i-1}{\lambda_i},\qquad
\xi_i=\lambda_i(\lambda_i-1),\qquad
\eta_i=\lambda_i(\lambda_i-1)^2 .
$$

有 $\xi_i=u_i/(1-u_i)^2$、$\eta_i=u_i^2/(1-u_i)^3$。这些 $u_i$ 乘性独立。若有非平凡乘积为一，取非零指数中的最大下标 $j$，考察 $\lambda_j$ 处的赋值即得矛盾。素数大小为 $\operatorname{poly}(d+1)$。

引入变量 $s$。曲线和横坐标取下列整系数多项式

$$
\begin{aligned}
a_1(s)&=1-s+s\widetilde a_1(T),&
a_j(s)&=s\widetilde a_j(T)\quad (j=2,3,4),\\
a_6(s)&=s(1-s)+s^2\widetilde a_6(T),&
x_i(s)&=(1-s)\xi_i+s\widetilde x_i(T).
\end{aligned}
\tag{3}
$$

令 $E_s$ 为相应的 $y^2+(a_1x+a_3)y=x^3+a_2x^2+a_4x+a_6$，省略系数中的 $T$。在 $s=0$ 得结点三次曲线 $y^2+xy=x^3$。代入标准判别式，有 $b_2(0)=1$、$b_4(0)=b_6(0)=0$、$b_8(s)=s+O(s^2)$，故

$$
\Delta(E_s)=-s+O(s^2),\qquad c_4(E_s)=1+O(s),\qquad c_6(E_s)=-1+O(s).
$$

横坐标 $\xi_i$ 上两个纵坐标为 $\eta_i$ 与 $-\xi_i-\eta_i$。根之差为 $\lambda_i(\lambda_i-1)(2\lambda_i-1)\ne0$。各自唯一提升为 $\mathbb Q[T][[s]]$ 中的 $Y_i^+(s),Y_i^-(s)$。两根在 $s=0$ 的差不依赖 $T$，因此提升递推在每次除法中只需除以非零有理常数。选择全部 $2^d$ 组符号可以恢复 (2) 在 $Y_I$ 基上的坐标。这一步保留纵坐标变量，故无需指定有理分支在 $s=1$ 是否收敛。

把外部权统一改为 $\widetilde c_j(T)^{Q_j+J_j}$。这样得到的清分母整式记为

$$
F(s,T,Y)=D(s,T)^e\sum_{x\in\mathcal B}
\prod_\alpha W_{v_\alpha(x)}\prod_\beta C_{b_\beta,w_\beta(x)}
\prod_j \widetilde c_j(T)^{Q_j(x)+J_j}
=\sum_I F_I(s,T)Y_I .
\tag{4}
$$

等号在环 (2) 经 (3) 代入后成立。$F_I\in\mathbb Z[s,T]$。例如可取

$$
M=\max(1,2L),\qquad M_T=m(L+2J),\qquad
A_*=A+\lceil\log_2(1+|\mathcal B|)\rceil
 +(L+2J)\lceil\log_2(4+mp+2\lambda_d^2)\rceil+2 .
$$

则 $\deg_s F_I\le M$、$\deg_T F_I\le M_T$，每个 $F_I(s,T)$ 的系数绝对值之和 $<2^{A_*}$。故每个 $F_I(1,T)$ 的各系数也有此界。这些界直接来自 (3) 的次数和各输入多项式的系数绝对值之和。

## 3. 形式 Tate 参数、坐标和尺度

下文用 $t$ 表示 Tate 参数，避免和有限域大小混淆。记

$$
S_j(t)=\sum_{\nu\ge1}\frac{\nu^j t^\nu}{1-t^\nu},\qquad
E^{\mathrm T}_t:\quad Y^2+XY=X^3-5S_3(t)X-\frac{5S_3(t)+7S_5(t)}{12}.
$$

标准 Tate 参数式为

$$
\begin{aligned}
X(U,t)&=\sum_{\nu\in\mathbb Z}\frac{t^\nu U}{(1-t^\nu U)^2}-2S_1(t),\\
Y(U,t)&=\sum_{\nu\in\mathbb Z}\frac{(t^\nu U)^2}{(1-t^\nu U)^3}+S_1(t).
\end{aligned}
\tag{5}
$$

参见 [Meier–Ozornova，附录 A.3 定理 A.8](https://www.ruhr-uni-bochum.de/imperia/md/images/mathematik/folder/lehrstuhlxiii/tmf07.pdf#page=32)。负下标项要先改写成非负 $t$ 次幂，例如 $X$ 中的 $-\nu$ 项与代入 $U^{-1}$ 的 $\nu$ 项相等。$Y$ 中的 $-\nu$ 项为 $-t^\nu U^{-1}/(1-t^\nu U^{-1})^3$，其中 $\nu>0$。因此当 $U(0)$ 非零且不为一时，(5) 可以逐阶计算。

置 $R(t)=\Delta(E^{\mathrm T}_t)/c_4(E^{\mathrm T}_t)^3=t+O(t^2)$，由形式复合逆及四次根提升唯一确定

$$
R(t(s))=\frac{\Delta(E_s)}{c_4(E_s)^3},\qquad
\gamma(s)^4=\frac{c_4(E_s)}{c_4(E^{\mathrm T}_{t(s)})},\qquad
t(s)=-s+O(s^2),\quad \gamma(0)=1.
$$

由 $c_4^3-c_6^2=1728\Delta$ 先得两个 $c_6$ 在缩放后平方相同。二者常数项同为 $-1$，故 $c_6(E_s)=\gamma^6 c_6(E^{\mathrm T}_{t(s)})$。完成平方并平移横坐标可见两条光滑泛纤维的同构为

$$
x+\frac{b_2(E_s)}{12}=\gamma^2\left(X+\frac1{12}\right),\qquad
2y+a_1x+a_3=\gamma^3(2Y+X).
\tag{6}
$$

对每组符号 $\epsilon_i=\pm1$，解 (6) 的第一式，取 $x=x_i(s)$、$X=X(U_i,t(s))$、$U_i(0)=u_i^{\epsilon_i}$。由于

$$
\partial_U X(U,0)=\frac{1+U}{(1-U)^3},
$$

初始导数非零，故 $U_i$ 唯一存在。第二式给出的 $y$ 正是对应的 $Y_i^{\epsilon_i}(s)$，因为它满足相同的二次方程和初值。由 (5) 求导还有 $U\partial_U X=2Y+X$。

## 4. 网函数的乘法型 theta 公式

记

$$
\begin{aligned}
\Theta(Z,t)&=\sum_{\nu\in\mathbb Z}(-1)^\nu t^{\binom{\nu}{2}} Z^\nu,\qquad
\Lambda(t)=\prod_{\nu\ge1}(1-t^\nu)^3,\\
A_i(v)&=2v_i^2-v_i\sum_j v_j,\qquad B_{ij}(v)=v_iv_j,\\
D_v&=\sum_i A_i(v)+\sum_{i<j} B_{ij}(v),\qquad Z_v=\prod_i U_i^{v_i},\\
G_v&=\prod_i\Theta(U_i,t)^{A_i(v)}
       \prod_{i<j}\Theta(U_i U_j,t)^{B_{ij}(v)} .
\end{aligned}
$$

对负整数也取 $\binom{a}{2}=a(a-1)/2$。各 $G_v$ 为单位，因为常数项涉及的 $u_i^{\epsilon_i}$ 和 $u_i^{\epsilon_i}u_j^{\epsilon_j}$ 均不为一。在上述分支上有

$$
\boxed{
W_v=(\gamma\Lambda)^{D_v-1}
  \prod_i U_i^{\binom{v_i}{2}}\ \frac{\Theta(Z_v,t)}{G_v}.}
\tag{7}
$$

**证明。** 对复数参数 $0<|t|<1$ 取 $z=-\log U$。对应周期格为 $\mathcal L=2\pi i\mathbb Z+(\log t)\mathbb Z$。由 (5) 或比较极部与常数项，$X+1/12=\wp_{\mathcal L}(z)$，且 $2Y+X=-\wp_{\mathcal L}'(z)$。此处负号与 $W_{2e_i}=2y_i+a_1x_i+a_3$ 一致。[Jacobi 三重积](https://dlmf.nist.gov/20.5.E9) 写成

$$
\Theta(Z,t)=(1-Z)\prod_{\nu\ge1}(1-t^\nu)(1-t^\nu Z)(1-t^\nu/Z).
\tag{8}
$$

因此 $F_0(z)=e^{z/2}\Theta(e^{-z},t)/\Lambda(t)$ 是奇整函数，格点为其全部单零点，$F_0'(0)=1$。由 $\Theta(tZ,t)=-Z^{-1}\Theta(Z,t)$，$F_0$ 平移一个周期时只乘以一次式的指数。它与 Weierstrass $\sigma_{\mathcal L}$ 的比值处处非零，其对数二阶导数为整椭圆函数，故为常数。奇性和导数归一化给出 $F_0(z)=\exp(cz^2)\sigma_{\mathcal L}(z)$，其中 $c$ 只依赖 $t$。

将此式代入 [Stange 定义 3.1 与命题 3.8](https://arxiv.org/pdf/0710.1316#page=15) 的 $\sigma$ 商。二次指数依照

$$
\Big(\sum_i v_i z_i\Big)^2=\sum_i A_i(v)z_i^2+
\sum_{i<j}B_{ij}(v)(z_i+z_j)^2
$$

严格抵消。式 (6) 将格缩放为 $\gamma^{-1}\mathcal L$，而 $\sigma_{\gamma^{-1}\mathcal L}(\gamma^{-1}z)=\gamma^{-1}\sigma_{\mathcal L}(z)$。于是尺度给出 $\gamma^{D_v-1}$。每个 $U_i$ 的半整数幂合并为 $(v_i^2-v_i)/2$，得到 (7)。例如在 $t=0$、$\gamma=1$ 时，$W_{2e_i}=U_i(1+U_i)/(1-U_i)^3=2Y_i+X_i$。另有 $W_{e_i-e_j}=x_j-x_i$，可交叉核对符号。

上述复恒等式在 $t=0$ 邻域给出形式恒等式。具体地，可先固定任一复数 $T$，由隐函数定理得到 $s=0$ 附近收敛的各分支，再比较系数。由于递推中待逆转的常数项均与 $T$ 无关，每阶系数是 $T$ 的有理系数多项式，所以恒等式在 $\mathbb Q[T][[s]]$ 上成立。

相除得到

$$
\boxed{
C_{b,v}=(\gamma\Lambda)^{(b^2-1)D_v}
\prod_i U_i^{\binom{bv_i}{2}-\binom{v_i}{2}}
 G_v^{1-b^2}\,\mathcal H_b(Z_v,t),\qquad
\mathcal H_b(Z,t)=\frac{\Theta(Z^b,t)}{\Theta(Z,t)} .}
\tag{9}
$$

当 $v\ne0$ 时，乘性独立保证在特征零的结点处 $Z_v(0)\ne1$。当 $v=0$ 时，取 $\mathcal H_b(1,t)=b$，这同时给出了规定值。辅助特征中可能有大量 $Z_v(0)=1$，所以下一步必须先消去 $\Theta(Z,t)$ 的除法。

## 5. 商的四盒展开

以下等式成立于 $\mathbb Z[Z,Z^{-1}][[t]]$

$$
\begin{aligned}
\Lambda(t)\mathcal H_b(Z,t)
={}&\sum_{j\ge0}\sum_{-j\le u\le j}\sum_{0\le r<b}
 (-1)^j t^{\binom{j+1}{2}} Z^{bu+r}\\
&+\Theta(Z^b,t)
\sum_{\nu\ge1,\ k'\ge0}(-1)^\nu
t^{\binom{\nu+1}{2}+\nu k'}(Z^{k'}-Z^{-k'-1}).
\end{aligned}
\tag{10}
$$

**证明。** 暂取 $0<|t|<1$。定义

$$
H(Z)=\sum_{\nu\in\mathbb Z}
\frac{(-1)^\nu t^{\binom{\nu+1}{2}}}{1-t^\nu Z}.
$$

在 $\mathbb C^\times$ 去掉可能的极点后局部正规收敛。移位并使用 $\sum_{\nu\in\mathbb Z}(-1)^\nu t^{\binom{\nu}{2}}=0$，可得 $H(tZ)=-ZH(Z)$。故 $H(Z)\Theta(Z,t)$ 在紧复环面 $\mathbb C^\times/t^{\mathbb Z}$ 上全纯，必为常数。取 $Z\to1$，由 (8) 知该常数为 $\Lambda(t)$。把 $\nu$ 与 $-\nu$ 的非零项配对，在 $|t|<|Z|<|t|^{-1}$ 且 $Z\ne1$ 处展开几何级数，得到

$$
H(Z)=\frac1{1-Z}
+\sum_{\nu\ge1,\ k'\ge0}(-1)^\nu
t^{\binom{\nu+1}{2}+\nu k'}(Z^{k'}-Z^{-k'-1}).
$$

另一方面 $\Theta(Z^b,t)$ 中的 $-j$ 与 $j+1$ 两项给出
$(-1)^jt^{\binom{j+1}{2}}(Z^{-bj}-Z^{b(j+1)})$。除以 $1-Z$ 后即为 (10) 的第一行。每阶 $t$ 系数只涉及有限项，所以由解析等式得到整系数 Laurent 多项式恒等式。特别地，$Z=1$ 处也可直接代入。由 (8) 约去 $1-Z$ 可再次验证 $\mathcal H_b(1,t)=b$。

由于 $t(s)$ 的阶为一，计算模 $s^{M+1}$ 时以下有限盒完全足够。

* 对 (7) 中的 $\Theta$，取 $-M\le l\le M+1$。
* 对 (10) 第一行，用 $j=a'+c'+\epsilon$、$u=a'-c'$，其中 $\epsilon=0,1$，$0\le a',c'\le M$，$0\le r<b$。这是两个三维盒。逆变换由 $j+u,j-u$ 共同的奇偶性决定。被截掉的项均有 $j>M$，额外保留的高阶项也不影响截断。
* 对第二行，用 $-M\le l\le M+1$ 展开 $\Theta(Z^b,t)$，再取 $1\le\nu\le M$、$0\le k'\le M$。括号拆成两项，得到另外两个三维盒。

每个 $\mathcal H_b$ 都另乘单位 $\Lambda^{-1}$。这样每个 $W$ 增加一个变量，每个 $C$ 增加三个变量和四个盒选项。若 $v$ 关于 $x$ 仿射，则 $Z_v$ 的新指数与 $v_i$ 相乘至多为二次，例如 $v_i(bu+r)$ 或 $v_i(bl-k'-1)$。$t$ 的指数非负且至多二次。符号可写成基 $-1$ 的一次幂。不需要按 $v=0$ 或 $Z_v=1$ 将原盒切开。

## 6. 辅助素数和两次插值

### 6.1 形式计算所需的单位

固定辅助素数 $\ell>3$。排除使下列有理数的分子或分母为零的素数

$$
u_i,\quad 1\pm u_i,\quad
\lambda_i(\lambda_i-1)(2\lambda_i-1),\quad
\xi_i-\xi_j,\quad 1-u_i^{\pm1}u_j^{\pm1}\quad(i<j).
$$

这些数非零，分子分母大小均为 $\operatorname{poly}(d+1)$。另排除使任一 $\widetilde c_j$ 成为零多项式的素数，每个多项式只需检查一个非零系数的素因子。选定 $\tau\in\mathbb F_\ell$，令 $T=\tau$，避开这些权多项式的根。

在 $\mathcal R=\mathbb F_\ell[s]/(s^{M+1})$ 中计算 (3)、(5)、(6) 的解和所有固定的 theta 基。幂级数逆元、复合逆、四次根和 $U_i$ 的逐阶递推只除以已保证为单位的常数项或导数。$\Theta(U_i,t)$ 与 $\Theta(U_iU_j,t)$ 的常数项均非零。用 (10) 后不再要求 $\Theta(Z_v,t)$ 可逆。由此所有形式恒等式可先在特征零证明，再按系数模 $\ell$ 约化，无需假定辅助特征上的解析一致化。算到 $M$ 阶只需保留 (5) 中 $|\nu|\le M$ 和各 $S_j$ 中 $\nu\le M$。采用朴素形式级数运算已足以在 $\operatorname{poly}(d,M,n,\log\ell)$ 位时间内得到这些固定的基。无需存储高阶有理系数。

### 6.2 先提升代表，再在 $s$ 上插值

把 (7)、(9)、(10) 展开到固定的一组选项。除去 $D^e$ 等与盒变量无关的公共乘子，每项均形如

$$
\prod_{\rho} B_\rho(s)^{P_\rho(z)},
\tag{11}
$$

其中 $z$ 包含原变量和新增变量，$B_\rho$ 为 $\mathcal R$ 中的固定基，$P_\rho$ 为在对应盒上取整数值的至多二次多项式。唯一可能不是单位的基是 $t(s)$，它的指数非负。对其余基，可选择已知的界 $|P_\rho|\le L_\rho$，改写为 $B_\rho^{P_\rho+L_\rho}(B_\rho^{-1})^{L_\rho}$。外部权已在 (4) 中移位，无需再次移位。所有指数现均非负。

总指数有统一的数值上界 $E_0=\operatorname{poly}(d,h,H,B,J,M)$。例如对每个网因子的各个幂逐一计数，未移位前每个幂的绝对值不超过 $32(1+BH+M)^2$，每因子有 $O((d+1)^2)$ 个幂，移位至多增至三倍，另加 $2J$。这包括新增变量乘原变量的交叉项。若需显式取值，可令

$$
E_0=2J+2048(h+1)(d+1)^2(1+BH+M)^2.
$$

截断环没有把 $s$ 送到非零域元素的求值同态。具体操作为每个基及所需逆元取次数不超过 $M$ 的普通多项式代表 $\widehat B_\rho(s)$。用这些代表、移位后的非负指数和相同的有限盒，定义普通多项式

$$
\widehat G(s)=\sum_z\prod_{\rho}\widehat B_\rho(s)^{P_\rho^{+}(z)}
\quad\text{于 }\mathbb F_\ell[s].
$$

此处把新增的逆元也列为基。$\deg\widehat G\le ME_0$，将 $\widehat G$ 模 $s^{M+1}$ 的结果恰是 (11) 在截断环中的和。该结论使用从多项式环到截断环的商映射。

令 $N_B$ 为用到的基的数目，取所有选项上界即可，固定一组选项时它是 $\operatorname{poly}(d,h,a)$。代表均为非零多项式，$t(s)$ 的代表也有非零一次项。排除其根至多损失 $MN_B$ 个点。若 $\ell>ME_0+MN_B+1$，就可选出 $ME_0+1$ 个非坏的标量点计算 $\widehat G$，普通插值后截断到 $M$ 阶。每组选项可以单独插值后在 $\mathcal R$ 中相加。也可共用所有选项的固定基，因其仅涉及 $t,\gamma,\Lambda,U_i,\Theta(U_i,t),\Theta(U_iU_j,t),-1$、已移位的权及所需逆元。公共因子 $D^e$ 可在截断环内最后乘入。

### 6.3 标量点上的二次相位

对每个非坏点，取 $\mathbb F_\ell^\times$ 的生成元 $g$。用枚举得到各基的指数 $\alpha_\rho$，位代价 $\operatorname{poly}(\ell)$。置 $m_0=\ell-1$ 和 $P(z)=\sum_\rho\alpha_\rho P_\rho^+(z)$。若 $b_j$ 是 $g^j$ 在 $[1,\ell-1]$ 的整数代表，$e(u)=\exp(2\pi i u)$，则所需的和为下列整数模 $\ell$ 的值

$$
\sum_z b_{P(z)\bmod m_0}
=\frac{1}{m_0}\sum_{\nu=0}^{m_0-1}
\left(\sum_{j=0}^{m_0-1} b_j e(-\nu j/m_0)\right)
\left(\sum_z e(\nu P(z)/m_0)\right).
\tag{12}
$$

对 $\binom{z_i}{2}$ 等整数值多项式，把系数作为有理数保留到相位中。即使 $m_0$ 是偶数也不需要模 $m_0$ 除以二。设新盒点数为 $V$。两个括号的绝对值分别至多 $\ell^2$、$V$。若两者的绝对误差均小于 $1/(16(\ell^2+V+1))$，以有理数累加所得实部的误差小于 $1/2$，四舍五入即为所求整数。第一括号可逐项使用多项式位长的三角函数逼近。第二括号就是命题要求的二次相位和。因 $\log V\le\log|\mathcal B|+O(h\log(2+M+B))$，不需要与 $V$ 成比例的精度。

### 6.4 从分支恢复纵坐标，再在 $T$ 上插值

对固定的 $\ell,\tau$，以上步骤给出 $F$ 在每组分支上的截断值。映射从 $Y_I$ 基的坐标到分支值，其矩阵是以下矩阵的张量积

$$
\begin{pmatrix}
1 & Y_i^+(s)\\
1 & Y_i^-(s)
\end{pmatrix}.
$$

各行列式在 $\mathcal R$ 中可逆。逐轴作二元逆变换用 $O(d2^d)$ 次环运算，恢复 $F_I(s,\tau)\bmod s^{M+1}$。因 $\deg_s F_I\le M$，这里已恢复整个普通多项式，**此时才可代入 $s=1$**。选 $M_T+1$ 个非坏的 $\tau$，对各 $F_I(1,T)$ 作插值。只需 $\ell>M_T+am+1$ 即可保证点数。无需使 $f$ 在辅助域分裂。

### 6.5 整数重构和原特征

取足够多的不同辅助素数，使其乘积超过 $2^{A_*+1}$。以上不等式给出的素数下限为全部数值参数的固定次多项式。需要跳过的额外素数个数至多为各权代表所选非零系数的位数之和。由初等素数计数下界，若下限、额外排除数及 $A_*+2$ 之和为 $U$，扫描至 $O((U+2)^2)$ 已有足够多的素数。允许用试除判素。因而素数个数、素数数值及两次插值的工作量均受固定次多项式控制。

带符号中国剩余重构给出所有 $F_I(1,T)$ 的整数系数。最后在 $\mathbb F_q$ 中代入 $T\bmod f$ 及 $Y_i=y_i$，再除以 $D(1,T)^e\prod_jc_j^{J_j}$，得到 (1)。此除数由输入条件保证非零。即使原特征为二或三，形式同构中的 $1/12$ 也从未在原域求值。整个过程的指数型分支数只来自 $2^d$ 个纵坐标分支与 $4^{h_1}$ 个商展开选项，故得到第 1 节的归约界。

## 7. 允许输入中有二阶点

这一扩充对奇素数阶子群上的应用可略去。将第 1 节的 $D$ 分成两部分

$$
D_X=\prod_{i<j}(x_j-x_i),\qquad D_C=\prod_i (L_i^2+4M_i),\qquad D=D_X D_C.
$$

由 [Stange 定理 4.4](https://arxiv.org/pdf/0710.1316#page=21)，$W_v$ 属于环 (2) 仅逆转 $D_X$ 所得的环。若 $d\ge2$，则[网函数商的公式 (3) 至 (5)](net-quotient.md) 取两个不同的标准基向量，此时三次式的分母为一。故 $C_{b,v}$ 也在这个环中。若 $d=1$，可添加第二个通用点 $P_2$ 并将指标扩为 $(v,0)$。由定义，其网值和商在通用函数域中均与第二点无关。乘以足够高的 $(x_2-x_1)^j$ 后，它们在两点通用环中有整系数表达。先按 $1,Y_2$ 唯一约化，再在 $1$ 的坐标中取 $x_2^j$ 系数，即得原来的一点表达式，故无需逆转 $Z_1=2Y_1+L_1$。

设 $U$ 为 (1) 任一项的网因子乘积。在自由基 $Y_I$ 上写

$$
D^e U=\sum_I P_IY_I .
$$

由上段，$D_X^e U$ 的各坐标只可能有 $D_X$ 的因子作分母。$D_C$ 关于 $a_3$ 首一，而 $D_X$ 与 $a_3$ 无关，二者在整系数多项式环中互素。由唯一分解，$P_I$ 均被 $D_C^e$ 整除。商的总次数至多 $L$。为控制位长，在 $a_3$ 上作首一多项式长除法，至多 $L+1$ 步。$D_C^e$ 的系数绝对值之和至多 $20^{de}$，故每步余式的系数绝对值之和至多乘以 $1+20^{de}$。把所有步骤产生的商项相加，可将 $A$ 安全地换为

$$
A'=A+(L+2)(2+5de).
$$

因此把第 2 至 6 节的 $D$ 换成 $D_X$，并将 $A$ 换成 $A'$，即可处理任意横坐标互异的仿射点。这一长除法只用来证明界，无需实际展开通用多项式。结点处的两个纵坐标分支始终由 (3) 保证分离，原曲线在 $s=1$ 处出现重根也不影响第 6.4 节在 $s=0$ 处的逆变换。

## 8. 两个局部核对

**一阶系数。** 在 (10) 取 $b=2$，第一行的 $t$ 次项系数为 $-\sum_{j=-2}^{3}Z^j$，第二行为 $(1-Z^2)(Z^{-1}-1)$。相加得到

$$
\Lambda(t)\mathcal H_2(Z,t)
=1+Z-t(Z^{-2}+2+2Z+Z^3)+O(t^2).
$$

直接用 (8) 展开得到同一式，$Z=1$ 时为 $2-6t+O(t^2)=2\Lambda(t)+O(t^2)$。这同时检验了负下标的几何级数方向。

**辅助特征中的可去零点。** 只检验常数项，取 $\lambda_1=2,\lambda_2=3$、两支均取正号，并在 $\mathbb F_{11}$ 中约化。此处 $11$ 适用于本例的局部系数核对，无需满足整个插值流程的素数下限。$U_1=6$、$U_2=8$，并有 $8^3=6$。令 $v=(1,-3)$，则 $Z_v=1$，$\Theta(Z_v,0)=0$。由 (9) 得 $G_v=2$，两个 $U_i$ 的幂积为 $6\cdot8^{15}=5$，故 $C_{2,v}=5\cdot2^{-3}\cdot2=4$。也可直接用[网函数商的三次式 (4)](net-quotient.md) 核对，式 (7) 给出

$$
\begin{aligned}
(W_{(2,-3)},W_{(0,-4)},W_{(1,-2)})&=(5,5,3),\\
(W_{(2,-2)},W_{(0,3)},W_{(1,-4)})&=(10,1,2).
\end{aligned}
$$

于是 $C_{2,v}=-(5\cdot5\cdot3+10\cdot1\cdot2)=4\bmod 11$。这说明 $\mathcal H_b(1,t)=b$ 只处理 theta 商，仍须保留 (9) 的其余乘子。
