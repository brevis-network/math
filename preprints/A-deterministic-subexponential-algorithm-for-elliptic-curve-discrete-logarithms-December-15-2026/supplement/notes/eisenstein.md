# 半空间的 Bernoulli 表示与权一 Eisenstein 级数

**研究状态。** 这条优化路线尚未闭合。下文证明一个复数域上的公共系数公式。它用一个作用于全部标签的单位剩余类，把每张表的截断长度从 $O(dM^2)$ 降到 $dM^{1+o(1)}$。公式中仍有需要同时求和的正整数双曲区域。这里没有得到消除这些约束的算法，也没有改进[主稿的剩余类方法](../paper/residue.tex)的渐近复杂度。

第 5 节给出一个下界，说明在全标签集上，上述截断长度一般已接近这种公共前缀公式所能达到的最短长度。第 6 节给出另一个独立的反例，排除直接把一次加权的正定一元 theta 乘积交给同一个线性泛函的办法。

## 1. 半空间与周期 Bernoulli 函数

设 $M\ge 4$ 为偶数，$d\ge 1$。用 $[k]_M\in\{0,\ldots,M-1\}$ 表示整数的非负剩余，定义
$$
 b_M(k)=
 \begin{cases}
 [k]_M/M-1/2 &[k]_M\ne 0,\\
 0 &[k]_M=0 .
 \end{cases}
$$
这是以零作为跳跃点取值的周期 $B_1$。对整数 $x$，令 $k=2x+1$。只要 $|k|<M/2$，直接检查正负两种情况即得
$$
 1_{x\ge 0}=\frac12+b_M(k+M/2)-b_M(k).
 \tag{1}
$$
对有界整数线性半空间可预先取足够大的 $M$。若 $4\mid M$，这两个标签都是奇数。$d$ 个半空间的乘积展开为至多 $3^d$ 项，每项只需处理若干 $b_M$ 的乘积。若起初是无限格和，使用式 (1) 前仍须另证保留范围及尾界。

## 2. 权一级数及两个尖点

令 $\tau$ 在复上半平面，$\mathrm e(v)=\exp(2\pi\mathrm i v)$，$q=\mathrm e(\tau)$，$\zeta=\mathrm e(1/M)$。采用 $\vartheta(z,\tau)=\theta_1(\pi z\mid\tau)$。此处 $q$ 是 [DLMF 第 20 章所用 nome](https://dlmf.nist.gov/20.1) 的平方。对 $(a,k)\not\equiv(0,0)\bmod M$，采用如下对数导数归一化的权一 Eisenstein 级数
$$
 E_{a,k}(\tau)=\frac1{2\pi\mathrm i}
   \frac{\partial_z\vartheta(z,\tau)}{\vartheta(z,\tau)}
       \bigg|_{z=(a\tau+k)/M}+\frac aM .
 \tag{2}
$$
只用这个定义及下面推导的性质，不对临界权的二维双向级数交换求和。[DLMF 式 20.2.6](https://dlmf.nist.gov/20.2.E6) 给出准周期公式。$z$ 加一时对数导数不变，$z$ 加 $\tau$ 时归一化对数导数减一，所以式 (2) 只依赖两个剩余类。分母的零点是周期格，所选非零扭点不会落在其中。

对 $\gamma=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)\in\mathrm{SL}_2(\mathbb Z)$ 记
$$
(f|_j\gamma)(\tau)=(C\tau+D)^{-j} f\left(\frac{A\tau+B}{C\tau+D}\right).
$$
则有
$$
 E_{a,k}|_1\gamma=E_{aA+kC,\,aB+kD}.
 \tag{3}
$$
为核对校正项，记 $L=(2\pi\mathrm i)^{-1}\partial_z\log\vartheta$。由 [DLMF 式 20.7.26 与 20.7.30](https://dlmf.nist.gov/20.7.viii) 在生成元上的变换，有
$$
 L(z,\tau+1)=L(z,\tau),\qquad
 L(z/\tau,-1/\tau)=\tau L(z,\tau)+z .
$$
对 $S=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ 代入 $z=(k\tau-a)/M$，$z+a/M=k\tau/M$，所以 $E_{a,k}|_1S=E_{k,-a}$。平移 $T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ 把 $k$ 改为 $k+a$。二者生成整个群，式 (3) 得证。

对 $0<a<M$，由 [Jacobi 乘积，DLMF 式 20.5.1](https://dlmf.nist.gov/20.5.E1) 得
$$
\begin{aligned}
 E_{a,k}&=b_M(a)
 -\sum_{j\ge0,\ r\ge1}\zeta^{kr}q^{(j+a/M)r}
 +\sum_{j\ge0,\ r\ge1}\zeta^{-kr}q^{(j+1-a/M)r}.
\end{aligned}
\tag{4}
$$
具体地，置 $Z=\mathrm e(z)$。乘积中依赖 $z$ 的因子为 $Z^{-1/2}(1-Z)\prod_{m\ge1}(1-q^mZ)(1-q^m/Z)$。将 $Z\partial_Z$ 作用在对数上，利用 $|q|<|Z|<1$ 展开各几何级数，得到式 (4) 的符号及常数。$a=0$ 且 $k\not\equiv 0$ 时将 $1-Z$ 单独保留，常数项是
$$
 -\frac12-\frac{\zeta^k}{1-\zeta^k}=\frac{1+\zeta^k}{2(\zeta^k-1)}.
$$
此时剩下的正阶部分从 $j=1$ 开始。由式 (3)，在任意尖点都只有非负次数，因此这些是全纯模形式。

以下取 $a=M/2$，简称 $E_k=E_{M/2,k}$。令 $Q=\mathrm e(\tau/2)$。有
$$
 E_k(\tau)=\sum_{j\ge0,\ r\ge1}(\zeta^{-kr}-\zeta^{kr})Q^{(2j+1)r},
 \qquad [q^0]\,(E_k|_1 S)=b_M(k).
 \tag{5}
$$
若 $k=0$，则 $E_0=0$，另一尖点的常数为零，与上面的跳跃点约定相符。$k=M/2$ 时也恒零。式 (5) 说明在无穷尖点，系数中 $k$ 只以加性相位出现。另一尖点直接给出有符号的周期仿射函数。

## 3. 群指数、宽度及共同缩短

令
$$
 I_0(M)=[\mathrm{SL}_2(\mathbb Z):\Gamma_0(M)]
       = M\prod_{\ell\mid M,\ \ell\text{ 素}} (1+1/\ell),\qquad
 I_1(M)=\varphi(M) I_0(M).
$$
第一个式子见 [Stein，第 6 章的维数公式及习题 6.1](https://wstein.org/books/modform/modform/dimension_formulas.html)。$\Gamma_0(M)$ 中的右下元模 $M$ 给到单位群的满射，核是 $\Gamma_1(M)$。因此 $I_1(M)=[\mathrm{SL}_2(\mathbb Z):\Gamma_1(M)]$。使用的是 $\mathrm{SL}_2$ 中的指数，全程不再除以二。

### 3.1 只看一个标签表时的代价

对固定 $0<a<M$，设 $g=\gcd(a,M)$、$L=M/g$。按式 (3) 逐个固定所有 $(a,k)$ 标签的群恰为
$$
 H_a=\{\gamma\in\Gamma_1(M)\mid B\equiv0\pmod L\}.
$$
事实上比较两个相邻的 $k$，先得 $C\equiv0,D\equiv1\pmod M$，再由行列式得 $A\equiv1$，最后要求 $aB\equiv0$。此处说的是固定标签，某个个别函数或乘积可能有更大对称群。$\Gamma_1(M)$ 上的 $B\bmod L$ 是满同态，因为 $T$ 属于其中。故 $H_a$ 的指数是 $L I_1(M)$，无穷尖点的平移宽度为 $L$，零尖点的平移宽度为 $M$。后一条由 $ST^jS^{-1}$ 的左下元为 $-j$ 看出。

为区别局部次数和 $q$ 的次数，若 $F$ 是 $H_a$ 上权 $d$ 的非零全纯模形式，且以 $q^{1/L}$ 为变量的首个非零次数为 $m$，则
$$
 m\le d L I_1(M)/12.
 \tag{6}
$$
取 $H_a\backslash\mathrm{SL}_2(\mathbb Z)$ 的各个 $F|_d\delta$ 的乘积，得到权 $d L I_1(M)$ 的非零一级全纯模形式。代表可包含 $1,T,\ldots,T^{L-1}$。这 $L$ 个因子的 $q$ 阶数都为 $m/L$，其余都非负，故乘积的 $q$ 阶至少是 $m$。用 [Stein 定理 2.11 的一级模形式价数公式](https://wstein.org/books/modform/stein-modform.pdf#page=31) 即得式 (6)。本文的截断论证在特征零，未在这一步使用模素理想的 Sturm 定理。

式 (4) 中写 $n=jM+a$ 或 $n=(j+1)M-a$，则 $q^{nr/M}$ 的局部次数为 $nr/g$。所以式 (6) 对应总的 $\sum nr\le d M I_1(M)/12$，改变 $a$ 的加法阶不会单靠这个界缩短 $\sum nr$。当 $a=M/2$，局部次数为 $\sum(2j+1)r$，表长的直接上界为 $O(dM^2)$。

### 3.2 同一个单位作用于所有标签

**命题。** 对固定偶数 $M\ge4$ 和 $d\ge1$，置
$$
 N=\left\lfloor\frac{d I_0(M)}6\right\rfloor .
$$
存在与 $\mathbf k$ 无关的 $c_{u,m}\in\mathbb Q(\zeta)$，其中 $u\in(\mathbb Z/M)^\times$，$0\le m\le N$，使
$$
 \boxed{\displaystyle
 \prod_{i=1}^d b_M(k_i)=
 \sum_{u\in(\mathbb Z/M)^\times}\sum_{m=0}^N
 c_{u,m}\,[Q^m]\,\prod_{i=1}^d E_{u k_i}(\tau).}
 \tag{7}
$$
因此只需 $\varphi(M)$ 张公共表，每张长度 $1+dM^{1+o(1)}$ 以内。可以直接用 $\prod_{\ell\mid M}(1+1/\ell)\le\sum_{r\le M}1/r\le 1+\log M$。当 $M$ 为二的幂时，$N=\lfloor dM/4\rfloor$。

**证明。** 取任意有限复系数 $b_{\mathbf k}$，设
$$
 F_u=\sum_{\mathbf k} b_{\mathbf k}\prod_{i=1}^d E_{u k_i},
 \qquad F=F_1 .
$$
假定每个 $F_u$ 以 $Q$ 为变量从零到 $N$ 阶的所有系数都为零。对任意 $\gamma\in\Gamma_0(M)$，$A$ 为奇数，故式 (3) 给出
$$
 F|_d\gamma=F_{[D]_M}(\tau+B).
$$
事实上第一个标签仍为 $M/2$，第二个变成 $Dk_i+BM/2$。把 $\tau$ 平移 $B$ 只给 $Q^m$ 乘 $(-1)^{Bm}$。所以对所有这些 $\gamma$，$F|_d\gamma$ 的 $q$ 阶数都至少为 $(N+1)/2$。

记 $H=H_{M/2}$，$t_0=[\Gamma_0(M):H]=2\varphi(M)$。若 $F\ne0$，取 $H\backslash\mathrm{SL}_2(\mathbb Z)$ 的全部共轭乘积，其中恰有 $t_0$ 个代表可在 $\Gamma_0(M)$ 内选取。该乘积的权为 $d t_0 I_0(M)$，而无穷尖点的 $q$ 阶数至少为
$$
 t_0(N+1)/2>d t_0 I_0(M)/12.
$$
这与一级价数公式矛盾。故 $F=0$，对 $F|_dS$ 取常数项，由式 (5) 得 $\sum_{\mathbf k}b_{\mathbf k}\prod_i b_M(k_i)=0$。因此表向量的每个线性关系都满足目标值的相同关系。线性泛函延拓给出式 (7)。输入表和目标值都在 $\mathbb Q(\zeta)$，用此域消元即可。证毕。

等式 (7) 只将每张表的前缀变短。扫描的是同一个 $u$，而非每个坐标各自选一个单位。$\varphi(M)(N+1)$ 仍可达 $O(dM^2)$ 量级。

### 3.3 不枚举 $M^d$ 个标签地求权

令 $K=\mathbb Q(\zeta)$，使用有限维代数
$$
 \mathcal R=\prod_{u\in(\mathbb Z/M)^\times} K[Q]/(Q^{N+1}).
$$
对每个 $k\bmod M$，由式 (5) 的有限除数和计算 $V_k=(E_{uk}\bmod Q^{N+1})_u$。在 $\mathcal R\oplus K$ 以 $(1,1)$ 起步。每层对已有行基的每行 $(V,z)$ 和每个 $k$ 形成 $(V V_k,z b_M(k))$，并只保留极大无关子集。固定 $k$ 的转移线性，故 $d$ 层后恰张成所有“前缀表向量和目标值”的联合行。解线性方程得到式 (7) 的任一组权。

行长为 $\varphi(M)(N+1)+1$。在每层保留原始乘积行作为基即可控制精度。每个实际乘积系数是至多 $(2(N+1)^2)^d$ 个带符号单位根之和，另一坐标分母整除 $(2M)^d$。把单位根的幂先模 $M$，再按 $\Phi_M$ 约化，幂基系数的位长为 $(d+M)^{O(1)}$。例如 $\Phi_M$ 的全部根的模为一，系数绝对值至多 $2^M$，约化次数小于 $M$ 的多项式至多要 $M$ 次首一消元。秩判定和求解也可在 $\mathbb Q$ 上执行，把每个未知数换成至多 $M$ 个有理坐标。系数乘法矩阵满足同类位长界，有理线性代数用子式界即可。因此此预处理可在 $(d+M)^{O(1)}$ 位时间内完成。这个界允许权的位长为 $M$ 的多项式，未证明它们只有 $\log M$ 的多项式位长，也没有直接把这些分母约化到任意有限特征。

## 4. 仍然需要计算的内层和

对整仿射标签 $k_i(x)$ 及有限权 $W(x)$，把式 (7) 代入 $\sum_x W(x)\prod_i b_M(k_i(x))$。固定 $u,m$ 后，系数和为
$$
 \sum_{\substack{j_i\ge0,\ r_i\ge1\\ \sum_i(2j_i+1)r_i=m}}
 \sum_x W(x)\prod_{i=1}^d
 \big(\zeta^{-u k_i(x)r_i}-\zeta^{u k_i(x)r_i}\big).
 \tag{8}
$$
把每个差展开只需 $2^d$ 个选择，幂相位是总次数至多二的整数值多项式。若 $W$ 是正定高斯乘有理二次相位，对固定的 $\mathbf j,\mathbf r$，内层可交给[归一化 theta 算法](normalized-theta.md)。在绝对可和的无限格情形，相应换序也成立。

关键困难是式 (8) 对所有 $\mathbf j,\mathbf r$ 的同时求和。整数二次式 $\sum_i(2j_i+1)r_i$ 的实二次部分不定，且每对下标都有正向约束。单独给这一个总二次式做圆周反演不能消去那些约束。固定 $j_i=0$ 时，正整数 $r_i$ 的可行组合在 $m\le N$ 范围已有 $\binom{N}{d}$ 个。此计数只说明逐个列出这些组合太贵，不构成其他算法的下界。若要在复数上近似式 (8)，还要给出与式 (7) 的权高相容的误差预算。

## 5. 频率支撑与额外同余的限制

下面的下界假设要在**全部标签向量** $\mathbf k\in(\mathbb Z/M)^d$ 上证明式 (7)，系数不能依赖标签。只在特殊标签子集上求值，或允许额外的多项式与相位，都需要另行分析。

用未归一化的有限 Fourier 变换。对 $r\not\equiv0\pmod M$，令 $z=\zeta^{-r}$。由有限几何级数求导，
$$
 \sum_{k=0}^{M-1} b_M(k) z^k
 =-\frac1{1-z}+\frac12
 =-\frac{1+z}{2(1-z)}.
 \tag{9}
$$
零频率处的和为零，另一个零点是 $r=M/2$。所以左侧 Bernoulli 乘积的 Fourier 支撑大小恰为 $(M-2)^d$。

对任何以 $N'$ 为上界的式 (7) 型表示，每个可能的频率向量均形如 $(\pm u r_i)_i$，$r_i>0$ 且 $\sum_i r_i\le N'$。总数至多 $\varphi(M)2^d\binom{N'}d$。于是必须满足
$$
 (M-2)^d\le\varphi(M)2^d\binom{N'}d,
 \qquad N'\ge\frac{d(M-2)}{2\exp(1)\varphi(M)^{1/d}}.
 \tag{10}
$$
最后一步用 $\binom{N'}d\le(\exp(1)N'/d)^d$。当 $\log M=O(d)$ 时，式 (10) 给出 $N'=\Omega(dM)$。因此同一公式族中，表长一般不能只靠更好的尖点零阶估计降到 $\operatorname{poly}(d)$。

若每个位置只允许 $r_i$ 属于至多 $R$ 个固定剩余类，且各集合只依赖 $u$ 和位置，则支撑大小至多 $\varphi(M)(2R)^d$。因此在上述参数下仍须 $R=\Omega(M)$。举例而言，对标签 $k$ 做加性平均 $M^{-1}\sum_{t\bmod M}\zeta^{-bt}E_{k+t}$，只留下 $r\equiv b$ 或 $-b$ 的正阶项，同时在另一尖点把 $b_M(k)$ 换成式 (9) 对应的单一频率。$b=M/2$ 时两项互消。即使 $u$ 在各表中变动，每个坐标只取多项式多个精确剩余类仍不足以恢复完整乘积。

还有一个直接针对奇标签符号的版本。令 $4\mid M$，在 $k=2x+1$、$x\bmod M/2$ 上取 $b_M(k+M/2)-b_M(k)$。该函数在前半周期取 $1/2$，后半周期取 $-1/2$。对两个半周期分别作等比求和，其 Fourier 支撑是全部奇频率，大小 $M/4$。若仍只使用式 (8) 的频率形式，原先支撑数上界不变，式 (10) 左端换为 $(M/4)^d$ 仍成立。

这些结论允许用不同的方法处理一个包含 $\Theta(M)$ 个剩余类的宽频带。它们没有排除这种做法。

## 6. 一个正定一元 theta 替代方案的 Walsh 反例

对偶数 $M$，定义一次加权的正定一元 theta 及其积
$$
 C_a(q)=\sum_{n\equiv a\ (M)} n q^{n^2},\qquad
 P(\mathbf a)=\prod_{i=1}^4 C_{a_i}(q),\qquad
 D(\mathbf a)=P(\mathbf a)+P(\mathbf a+\mathbf h),\quad
 \mathbf h=\tfrac M2(1,1,1,1).
$$
这里 $q$ 可视为形式变量。取
$$
 H=\tfrac12
 \begin{pmatrix}
 1&1&1&1\\
 1&1&-1&-1\\
 1&-1&1&-1\\
 1&-1&-1&1
 \end{pmatrix},\qquad R=\operatorname{diag}(1,1,1,-1).
$$
当 $\sum_i a_i$ 为偶数时，$H\mathbf a$ 和 $HR\mathbf a$ 都是整数向量。有整条级数的恒等式
$$
 D(\mathbf a)=D(H\mathbf a)-D(HR\mathbf a).
 \tag{11}
$$
事实上 $D(\mathbf a)$ 是在 $\mathbf a+\Lambda$ 上对 $p(x)q^{\|x\|^2}$ 求和，其中 $\Lambda=M\mathbb Z^4+\mathbb Z\mathbf h$，$p(x)=\prod_i x_i$。$H$ 保持 $\Lambda$，因为每个 $H(Me_i)$ 与 $\mathbf h$ 同余模 $M$，$H\mathbf h=Me_1$，且 $H^2=I$。$R$ 也保持该格。二者正交，且
$$
 p(Hx)-p(HRx)=p(x).
$$
这个多项式恒等式可直接把 $16p(Hx)$ 写作
$((x_1+x_2)^2-(x_3+x_4)^2)((x_1-x_2)^2-(x_3-x_4)^2)$，
再对 $x_4$ 取奇部。逐个平方范数作变量替换即得式 (11)。

现取 $M=12$，$\mathbf a=(1,1,1,5)$，故 $H\mathbf a=(4,-2,-2,2)$、$HR\mathbf a=(-1,3,3,-3)$。若有一个公共线性泛函把 $P(\mathbf v)$ 送到 $\prod_i 12 b_{12}(v_i)$，则 $D$ 在上述三组标签处应取 $130,160,162$。但 $130\ne160-162$。同样，若目标是一维居中符号的四重积，约定 $0<[v]_{12}<6$ 时为正，$6<[v]_{12}<12$ 时为负，三个 $D$ 的目标值都是二，也违反式 (11)。这个例子没有使用符号在端点的约定。把 $M$ 及三组标签同时乘任一正整数，同样得到反例。

因此对这些模数，不论取多长的系数前缀，单凭这组 $P$ 的公共系数权都无法恢复目标。反例只涉及指定的一元正定 theta 家族。式 (5) 的 Eisenstein 级数仍满足式 (7)，其尚待解决的环节是式 (8) 的联合求和。

## 7. 有限样例核查

取 $M=4,6,8,10,12,14$，$a=M/2$，遍历每个 $k\bmod M$。在 $\tau=0.27+0.99\mathrm i$ 处用八十位十进制精度的 theta 函数及导数核对 $S,T$ 两个变换。再把式 (5) 对 $j$ 的和按等比公式求出，保留 $1\le r\le100$。三类比较合计的最大绝对差小于 $4\cdot10^{-81}$。

对同一组 $M$ 和 $1\le d\le4$，取 $M=10$ 时的素数 $1021$，其余取 $1009$。在对应素域里选本原 $M$ 次单位根，取 $1\le k_1\le\cdots\le k_d<M/2$，按式 (7) 的 $N$ 生成所有行。二十四组测试中，附加目标列前后矩阵秩相等。式 (9) 的支撑数也分别等于 $M-2$。这个有限域测试只检查所选特征处的有限矩阵。

对 $M=6,8,10,12$，枚举 $\mathbf a\in\{0,1,2\}^4$ 中坐标和为偶数的向量，每种模数各有四十一组。用整数卷积计算到 $q^{160}$，式 (11) 逐项成立。这些数值与有限样例检查不替代上文的证明。
