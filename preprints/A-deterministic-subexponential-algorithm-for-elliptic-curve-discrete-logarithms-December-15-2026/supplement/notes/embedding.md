# 配对转移中的两个规模参数

**结论。** 设 $E/\mathbb F_q$，$q=p^f$，输入含素数 $r\ne p$、阶为 $r$ 的点 $P$ 及待判定的 $Q\in E(\mathbb F_q)$。记

$$
k=\operatorname{ord}_r(q),\qquad
n=\lceil\log_2 r\rceil,\qquad
N=\max\{32,n,\lceil k\log_2 q\rceil\}.
$$

接受下文列出的参考稿命题 4.1，存在经典 Las Vegas 算法，返回 $0\le x<r$ 使 $Q=[x]P$，或正确判定无解。其期望位时间和峰值工作位数为

$$
\boxed{\displaystyle
 \mathbb E T\ \le\ N^{O(1)} L_r[1/2,2\sqrt 6],
 \qquad S\ \le\ N^{O(1)}.}
\tag{1}
$$

这里 $L_z[1/2,c]=\exp((c+o(1))\sqrt{\ln z\ln\ln z})$ 表示渐近上界。设 $X_z=\sqrt{\ln z\ln\ln z}$。由 $r\le(\sqrt q+1)^2$ 可知

| 对嵌入度的限制 | 式 (1) 给出的期望时间上界 |
| --- | --- |
| $k=(\log q)^{O(1)}$ | $L_q[1/2,2\sqrt 6]$，工作空间为 $(\log q)^{O(1)}$ |
| $\ln k=o(X_q)$ | $L_q[1/2,2\sqrt 6]$，空间仍按 $N$ 计 |
| $\ln k=O(X_q)$ | $L_q[1/2,O(1)]$，常数含有 $N^{O(1)}$ 的贡献 |

当 $r$ 有界时直接枚举即可。若关心 $L_r$ 口径，保持常数 $2\sqrt6$ 的充分条件是 $\ln N=o(X_r)$。这一配对规约本身不处理一般大嵌入度，主稿另用椭圆网求和。第 5 节给出无条件存在的普通素数阶曲线族，其 $k$ 至少为 $q/(\log q)^{14}$ 的常数倍。

**参考稿依赖。** 本文使用用户提供的 Kaiyi Zhang, *Deterministic discrete logarithms in finite fields via lattice Gaussian sums*, v2.2, 2026 年 12 月 13 日，文件名为 `deterministic-discrete-logarithms.pdf`。第 2 至 4 节把该稿第 2 至 4 节的算术规约改写为已知子群阶的情形，给出相应的参数证明。第 4 节引用该稿命题 4.1 的复指数和位复杂度界，未在此重证其数值分析、格算法或形式化内容。式 (1) 是据此得到的推论。第 5 至 7 节的限制性结论独立于该稿。本文不假设关系矩阵的随机性、光滑概率或低消元次数，也不需要 GRH 才能得到式 (1)。

## 1. 用约化 Tate 配对进入 $r$ 阶单位根群

令 $K=\mathbb F_{q^k}$。因 $r\mid |K^\times|$，存在完美配对

$$
t_r:E(K)[r]\times E(K)/rE(K)\longrightarrow \mu_r(K).
$$

可参见 [Bruin, *The Tate pairing for Abelian varieties over finite fields*, §1 与定理 4.1](https://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf)。这里的配对已经做了 $(|K|-1)/r$ 次幂的约化。第二个自变量需要的是商群中的类，允许 $k=1$，也允许 $r^2\mid\#E(K)$。

先验证 $[r]Q=O$，否则无解。对均匀的 $R\in E(K)$，令

$$
g=t_r(P,\bar R),\qquad h=t_r(Q,\bar R).
$$

由完美性和 $r$ 为素数，$t_r(P,-)$ 满射，故 $\Pr(g=1)=1/r$。重抽至 $g\ne1$，此时 $g$ 的阶正好为 $r$。若 $Q=[x]P$，则 $h=g^x$。反过来，$h\in\mu_r(K)$ 总有一个以 $g$ 为底的指数，故最后必须在曲线上验证 $[x]P=Q$。若失败，真解本应给出同一个唯一的指数，因而可以判定无解。

计算 $k$ 可逐次乘 $q\bmod r$ 至首次回到 $1$，代价 $O(k\,\mathrm{poly}(\log q))$。构造扩域、抽点及配对的期望位时间为 $N^{O(1)}$。为明确随机性来源，给出细节。

* 在 $\mathbb F_q$ 上抽取首一 $k$ 次多项式并验证不可约性，平均需 $O(k)$ 次。若得到塔表示，可均匀抽取 $K$ 的元素，以 $\mathbb F_p$ 上的线性代数验证其幂是否为一组基。落入真子域的概率至多 $\sum_{d\mid fk,\ d<fk}p^{d-fk}$，当 $fk$ 增大时趋于零。小次数可以直接处理。有限域算法参见 [Rabin, *Probabilistic Algorithms in Finite Fields*](https://epubs.siam.org/doi/10.1137/0209024)。
* 在一般 Weierstrass 模型上，每个横坐标分配两个槽，按固定次序放入对应的不同纵坐标，缺失的槽置空，无穷远点另占一个槽。均匀抽槽，遇空重抽。每个点恰占一个槽，Hasse 界保证期望抽取次数为常数。每次只需求解至多二次的方程，特征 $2$ 同样适用。
* 对 $A=P,Q$，Miller 算法在 $O(\log r)$ 步中计算除子为 $r(A)-r(O)$ 的函数在代表除子 $(R+S)-(S)$ 上的值。可以固定 $R$，另抽 $S$ 避开中间直线、竖线的零极点。每一步排除 $O(1)$ 个点，共 $O(\log r)$ 个，若域太小则直接枚举有限个小规模情形。该操作不改变 $\bar R$ 的分布。若 $A=O$，配对值直接取 $1$。参见 [Galbraith, *Mathematics of Public Key Cryptography*, §§26.3–26.4](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch26.pdf)。

随机步骤都可验证并重试。后续在给定幂基和 $g,h$ 时的规约是确定性的。本文没有证明整个椭圆曲线算法有确定性最坏时间界。

## 2. 两个求和区间都只需子群阶

对 $0\le U\le r$，定义

$$
H(U)=\#\{0\le i<U:g^i=h\}.
$$

因 $\operatorname{ord}(g)=r$，$H(U)\in\{0,1\}$。在 $K$ 中有

$$
\sum_{i=0}^{U-1}\sum_{j=0}^{r-1}(g^i h^{-1})^j
 =r H(U).
\tag{2}
$$

每个比值都是 $r$ 次单位根，内和在比值为 $1$ 时等于 $r$，在其他情形等于 $0$。由于 $p\nmid r$，可直接在特征 $p$ 下除以 $r$。这一步省去了处理计数回绕所需的高特征提升。$H(0)=0$、$H(r)=1$，二分求出唯一的 $x$ 满足 $H(x)=0$、$H(x+1)=1$，用 $O(n)$ 次计数。

取 $1\le d\le n$，$B=2^{\lceil n/d\rceil}$。将 $i,j$ 写成 $d$ 位 $B$ 进制，数字向量分别为 $x=(x_a)$、$y=(y_b)$，下标从 $0$ 起。此处 $x$ 仅表示数字向量。设

$$
m=fk,\qquad K=\mathbb F_p[Y]/(F),\qquad
F=Y^m-\sum_{u<m}c_uY^u,\quad 0\le c_u<p.
$$

记 $U_{ab}(Y),V_b(Y)$ 为 $g^{B^{a+b}},h^{-B^b}$ 的次数小于 $m$、系数取 $[0,p)$ 代表的整数多项式。只提升这 $s=d^2+d$ 个基。考虑形式上的整数多项式

$$
Z(Y)=
\sum_{0\le i<U,\ 0\le j<r}
\prod_{a,b<d}U_{ab}(Y)^{x_a y_b}
\prod_{b<d}V_b(Y)^{y_b}.
$$

设 $M=d^2B^2+dB$、$J=(m-1)M$。从总指数界与乘法下的 $\ell^1$ 范数次乘性得到

$$
Z\bmod(p,F)=rH(U),\quad
\deg Z\le J,\quad \|Z\|_1\le r^2(mp)^M.
\tag{3}
$$

不用展开 $Z$。按首个与端点不同的最高位拆分，每个前缀至多有 $d$ 个整数盒。若端点等于 $B^d$，整个区间就是一个盒。故双和只需至多 $d^2$ 个 $2d$ 维盒，每盒至多 $r^2$ 个格点。

## 3. 每个辅助素数只做一次标量求值

本节证明可用不超过

$$
R_0=(M+1)(N+1)^{10}
$$

个不超过 $R_0$ 的不同奇素数 $\ell\ne p$，各做一次 $Z(t_\ell)\bmod\ell$ 即可恢复 $H(U)$。每个 $t_\ell$ 使所有数字基非零。除求值外，位时间 $R_0^3 N^{O(1)}$，工作位数 $N^{O(1)}$。下述证明沿用参考稿第 3 节的分块短乘子方法，特别区分控制数字的 $n$ 和控制域表示的 $N$。

### 3.1 公共平移和可用素数

对 $0\le\nu<R_0$ 置 $F_\nu=F-\nu p$。取统一界

$$
A_*=(R_0+m+1)p,\qquad
H_*=1+2n+M\lceil\log_2(mp)\rceil+J\lceil\log_2 A_*\rceil .
$$

用首一关系递降次数，可得 $\|Y^u\bmod F_\nu\|_1\le A_*^u$。因而

$$
z= Z\bmod F_\nu,\quad \|z\|_1<2^{H_*},\qquad
\|UV\bmod F_\nu\|_1
\le A_*^{2m-2}\|U\|_1\|V\|_1
\quad(\deg U,\deg V<m).
$$

设

$$
D_* = 1+m+\lceil\log_2 m\rceil+(2m-2)\lceil\log_2 A_*\rceil,\qquad
h_*=2mD_*,\qquad G_*=2m(H_*+3).
$$

需要 $\lceil G_*/h_*\rceil$ 个块，每块 $h_*$ 个不同的可用素数。这里的可用指 $F_\nu$ 模该素数有一个根满足所有数字基非零。

因为 $d,m\le N$，$B\le 2^n$，所以 $\log_2 R_0=O(N)$，$H_*=O((M+1)N^2)$，$G_*+h_*=O((M+1)N^3)$。素数定理给出 $\gg R_0/\log R_0$ 个候选。排除 $2,p$、不超过 $2s(m-1)$ 的素数以及使某个数字基成为零多项式的素数。每个基取一个非零系数，它最多有 $N$ 个不同素因子，故排除总数为 $O(N^3)$。

其余每个 $\ell$ 有至少 $\ell/2$ 个 $t$ 不使任何基为零。映射 $t\mapsto F(t)/p\bmod\ell$ 的纤维大小至多 $m$，所以至少 $\ell/(2m)$ 个平移剩余类可用。每个剩余类在 $[0,R_0)$ 至少出现 $R_0/(2\ell)$ 次。于是有平移使可用素数数目

$$
\gg\frac{R_0}{m\log R_0}
\gg (M+1)N^8.
$$

当 $N$ 充分大，这超过 $G_*+h_*$。按顺序试完平移、素数与根即可，若未找齐则枚举原问题。该回退仅影响有界的 $N$，无需预先给出渐近阈值。

### 3.2 分块乘子与单系数

令 $W$ 为块内素数之积，$T_W$ 是各 $t_\ell$ 的 CRT 合并值。取模 $W$ 的首一多项式

$$
C_W(Y)=\frac{F_\nu(Y)-F_\nu(T_W)}{Y-T_W},
$$

其除法先在整数多项式中完成。将 $C_W$ 系数取整数代表，首一项保持为 $1$。在次数小于 $m$ 的多项式系数空间中考虑基

$$
W,\ WY,\ldots,WY^{m-2},\ C_W .
$$

若 $m=1$，基只含 $1$。格行列式绝对值为 $W^{m-1}$，与 $p$ 互素。用参数 $3/4$ 的 LLL 规约，取首向量 $U_W$。固定舍入规则以便重算。基变换幺模，故 $U_W$ 模 $p$ 非零，其次数小于 $m$，在 $K$ 中也非零。又对每个 $\ell\mid W$，

$$
(Y-t_\ell)U_W=0\bmod(F_\nu,\ell).
$$

事实上该式对整组基都成立，且不要求所选根为单根。标准 LLL 长度界与 $W\ge2^{h_*}$ 给出

$$
A_*^{2m-2}\|U_W\|_1
\le A_*^{2m-2}\sqrt m\,2^{(m-1)/4}W^{1-1/m}
\le W^{1-1/(2m)} .
$$

令 $\Pi=\prod_W W$，$A=\prod_W U_W\bmod F_\nu$，$L=Az\bmod F_\nu$，均先视作整数运算。逐块乘入并约化，得到

$$
\|L\|_1< 2^{H_*}\Pi^{1-1/(2m)}\le\Pi/8.
$$

因为 $A$ 在 $K$ 中非零，存在 $a=[Y^j]A$ 满足 $p\nmid a$。取 $c=[Y^j]L$，由式 (3) 和上面的局部消去式得到

$$
c\equiv arH(U)\pmod p,\qquad
c\equiv aZ(t_\ell)\pmod\ell\quad(\ell\mid\Pi).
\tag{4}
$$

后一式利用 $Z(Y)-Z(t_\ell)$ 被 $Y-t_\ell$ 整除。它说明一次标量求值就足够。

### 3.3 流式带符号 CRT

记 $\Pi_\ell=\Pi/\ell$，$u_\ell=[aZ(t_\ell)\Pi_\ell^{-1}]_\ell$，方括号表示最小非负剩余。由式 (4)，存在整数 $w$ 使

$$
\sum_{\ell\mid\Pi}u_\ell\Pi_\ell=c+w\Pi,\qquad
\sum_{\ell\mid\Pi}\frac{u_\ell}{\ell}=w+\frac c\Pi .
$$

各分数向下截到 $\lceil\log_2(8R_0)\rceil$ 个二进制小数位，总截断误差不超过 $1/8$。因 $|c|/\Pi<1/8$，舍入到最近整数精确给出 $w$。并行累加第一式左侧模 $p$，减去 $w\Pi\bmod p$ 得 $c\bmod p$。再乘 $(ar)^{-1}\bmod p$，即恢复取值为 $0$ 或 $1$ 的 $H(U)$。

每块的模数位长 $O(h_*\log R_0)$，LLL 输入长度和位复杂度都是 $N^{O(1)}$。首次扫描按模 $p$ 计算 $A,\Pi$ 并选择 $j$。针对每个 $\ell$，用相同平移和规则重建各块，按模 $\ell$ 计算 $a$，跳过 $\ell$ 累乘出 $\Pi_\ell\bmod\ell$ 和 $\Pi_\ell\bmod p$，随后才调用一次标量求值。选择平移至多花 $R_0^3N^{O(1)}$ 位时间，每次固定平移的完整扫描至多 $R_0^2N^{O(1)}$。总共 $O(R_0)$ 次扫描，无需存储 $\Pi$、$Z$ 或全部素数列表。

## 4. 复指数和与时间常数

若 $N\ge r$，直接枚举已在 $N^{O(1)}$ 内。下设 $N<r$，从而 $\log_2 N\le n$。对一个选中的 $\ell$，置 $\kappa=\ell-1$，$b=n+\lceil\log_2\ell\rceil$。由 $R_0$ 的定义，$n\le b=O(n)$，这里仍用**阶的位长** $n$。

取模 $\ell$ 的原根 $\omega$，把所有数字基在 $t_\ell$ 处的值写成 $\omega$ 的幂，得指数矩阵 $\alpha$ 与向量 $\beta$。穷举原根并逐次乘幂找这些小模数的指数，用 $O(\ell^2+\ell s)$ 次模运算、$N^{O(1)}$ 空间。记 $e(z)=\exp(2\pi\mathrm i z)$，$D(x,y)=x^\top\alpha y+\beta^\top y$，$f_u=[\omega^u]_\ell$。对每个数字盒 $\mathcal B$，有整数等式

$$
\begin{aligned}
\sum_{(x,y)\in\mathcal B}f_{[D(x,y)]_\kappa}
&=\frac1\kappa\sum_{t<\kappa}F_t S_t,\\
F_t&=\sum_{0\le u<\kappa} f_u e(-tu/\kappa),\\
S_t&=\sum_{(x,y)\in\mathcal B}e(tD(x,y)/\kappa).
\end{aligned}
$$

这里及以下频率从 $0$ 开始。等式是有限傅里叶反演，左侧模 $\ell$ 为所需盒贡献。$|F_t|,|S_t|\le2^{2b}$。若两因子绝对误差均不超过 $2^{-20b}$，用精确二进有理数乘加后，平均值误差至多 $2^{1-18b}+2^{-40b}<1/2$，据此舍入实部。$F_t$ 可直接逐项算到该精度，所有频率共花 $\ell^2\,\mathrm{poly}(n)$ 位时间。相位归约到一圈内后，可用多项式位精度的 $\pi$ 近似与 Taylor 展开，每个相位的绝对误差取 $2^{-24b}$ 即够。

**引用的分析命题。** 参考稿命题 4.1，式 (4.2) 至 (4.4)，在上述 $d,B,n,b$ 及有理系数位长为 $\mathrm{poly}(n)$ 时，设

$$
D_0=2d,\qquad \mu=128(b+1),\qquad
\lambda=b+D_0\lceil\log_2\mu\rceil .
$$

则每个 $S_t$ 的 $2^{-20b}$ 绝对精度可用 $\mathrm{poly}(n)$ 工作位和下述位时间取得

$$
T_{\mathrm{sum}}\le
2^{O(D_0)}\mathrm{poly}(n)
(\log_2 B+\log_2\mu)^{D_0}
\left(\sqrt{D_0}+\sqrt{\lambda/D_0}\right)^{D_0}.
\tag{5}
$$

把 $t\alpha/\kappa$、$t\beta/\kappa$ 逐项模 $1$ 即得要求的系数，分母不超过 $\kappa$，故满足位长条件。辅助素数个数、每个素数的频率数各至多 $R_0$，盒数和二分次数均为 $\mathrm{poly}(n)$。合计

$$
T_{\mathrm{count}}\le N^{O(1)}\big(R_0^3+R_0^2T_{\mathrm{sum}}\big).
$$

置 $u=\log_2 n$，$X=\sqrt{nu}$，$d\sim c_0\sqrt{n/u}$，$c_0>0$ 为常数。于是

$$
\log_2(M+1)=(2/c_0+o(1))X,\qquad
\lambda=O(n),\qquad
\log_2 T_{\mathrm{sum}}\le(3c_0/2+o(1))X.
$$

最后一式中，式 (5) 的两项幂底取对数后分别为 $\tfrac12u+O(\log u)$ 与 $\tfrac14u+O(\log u)$，再乘 $2d$。将 $R_0$ 中的 $(N+1)^{10}$ 并入 $N^{O(1)}$，指数主项系数为

$$
\max\{6/c_0,\ 4/c_0+3c_0/2\}.
$$

取 $c_0=\sqrt{8/3}$，第二项达到极小值 $2\sqrt6$ 且大于第一项。整数取整只改动低阶项。由 $(\ln 2)X\sim\sqrt{\ln r\ln\ln r}$，结合第 1 节得到式 (1)。

这个改动利用的是已知阶 $r$，直接把 $|K|=q^k$ 代入参考稿定理 1.1 会在指数中出现 $\sqrt{k\ln q\ln(k\ln q)}$。式 (1) 把 $k$ 对位时间的影响放进显式表示的多项式因子。若 $k$ 本身指数大，仍然不能忽略这个因子。

## 5. 无条件存在接近线性嵌入度的普通素数阶族

**命题。** 对每个充分大的实数 $Y$，有 $\gg Y^{3/2}/(\ln Y)^2$ 对不同质数 $Y<r<p\le2Y$ 满足

$$
p-r\le\lfloor\sqrt Y\rfloor,\qquad
\operatorname{ord}_r(p)>Y/(\ln Y)^{14}.
\tag{6}
$$

每对都对应某条普通 $E/\mathbb F_p$，其有理点群阶恰为 $r$。这是质数对计数，未对曲线同构类作均匀抽样的概率断言。

**证明。** 记 $H=\lfloor\sqrt Y\rfloor$。将 $(Y,2Y]$ 分为 $O(\sqrt Y)$ 个长度不超过 $H$ 的区间。若各区间含 $n_i$ 个质数，素数定理与 Cauchy 不等式给出

$$
\sum_i\binom{n_i}2
\ge\frac12\left(\frac{(\sum_i n_i)^2}{\#\{i\}}-\sum_i n_i\right)
\gg Y^{3/2}/(\ln Y)^2 .
$$

固定较小的质数 $r$。对每个 $d\mid r-1$，置

$$
A_d=\{a:1\le a\le H,\ a^d\equiv1\pmod r\}.
$$

所有 $a,b\in A_d$ 的整数积 $ab$ 不超过 $H^2<r$，且模 $r$ 为 $d$ 次单位根，故乘积集合大小至多 $d$。对各乘积的表示数使用 Cauchy 不等式，得到

$$
|A_d|^4
\le d\,\#\{1\le a,b,c,e\le H:ab=ce\}
\le 2dH^2(1+\ln H).
$$

末式把 $a/c=e/b$ 写成既约分数 $u/v$。给定 $\max(u,v)=j$ 的分数至多 $2j$ 个，分别有 $\lfloor H/j\rfloor^2$ 种倍数选择。按 $j$ 求和即得。

若 $p-r=a\le H$ 且 $\operatorname{ord}_r(p)\le K_0$，则 $a$ 属于某个 $d\mid r-1,\ d\le K_0$ 的 $A_d$。利用 $\sum_{n\le2Y}\tau(n)=O(Y\ln Y)$，坏对总数至多

$$
\sum_{\substack{Y<r\le2Y\\r\ {\mathrm{prime}}}}
\tau(r-1)\big(2K_0H^2(1+\ln H)\big)^{1/4}
\ll Y\ln Y\,(K_0Y\ln Y)^{1/4}.
$$

约数和估计直接由 $\sum_{a\le2Y}\lfloor2Y/a\rfloor$ 得到。令 $K_0=Y/(\ln Y)^{14}$，上界为 $O(Y^{3/2}/(\ln Y)^{9/4})$，相对同段质数对总数为 $o(1)$。这证明了式 (6)。

最后令 $t=p+1-r$。有 $0<t\le H+1<2\sqrt p$ 且 $p\nmid t$。[Waterhouse, *Abelian varieties over finite fields*, 定理 4.1(1)](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf) 保证存在迹为 $t$ 的普通曲线，故 $\#E(\mathbb F_p)=p+1-t=r$。证毕。

## 6. 同特征乘法转移和 GRH 的适用范围

以下限制关注把阶 $r$ 子群非平凡地同态转入某个显式结构的途径。因 $r$ 是素数，非平凡像必含阶 $r$ 元。

**有限维代数。** 若含幺结合 $\mathbb F_q$ 代数 $A$ 的单位群含阶 $r$ 元 $a$，则 $\dim_{\mathbb F_q}A\ge k$。左乘算子 $L_a$ 的阶恰为 $r$，最小多项式整除可分多项式 $T^r-1$。它有某个非平凡 $r$ 次单位根特征值，其在 $\mathbb F_q$ 上的次数为 $k$。更一般地，任何 $\operatorname{GL}_d(\mathbb F_q)$ 中的阶 $r$ 元都要求 $d\ge k$。允许非交换、幂零元或域的直积不改变这个结论。

**代数环面。** 若 $d$ 维 $\mathbb F_q$ 环面 $T$ 的 $T(\mathbb F_q)$ 含阶 $r$ 元 $a$，则

$$
d\ge\varphi(k).
$$

取几何字符格 $X^*(T)\simeq\mathbb Z^d$，算术 Frobenius $\sigma:z\mapsto z^q$ 在其上的作用矩阵 $C$ 具有有限阶，因为环面在某个有限扩域上分裂。固定原始 $r$ 次单位根 $\zeta$，定义线性泛函 $v$ 使 $\chi(a)=\zeta^{v(\chi)}$。字符分离几何点，所以 $v\bmod r$ 非零。$\sigma(a)=a$ 给出 $vC=qv\bmod r$。矩阵 $C$ 在有理数上的特征多项式分解为圆分多项式的乘积，某个因子 $\Phi_j$ 满足 $\Phi_j(q)\equiv0\bmod r$。于是 $q^j=1\bmod r$，$k\mid j$，故 $d\ge\deg\Phi_j=\varphi(j)\ge\varphi(k)$。即便只用初等界 $\varphi(k)\ge\sqrt{k/2}$，式 (6) 的族也迫使维数超出 $L_q[1/2,O(1)]$。初等界可按素数幂相乘验证，$\varphi(\ell^a)^2/\ell^a\ge1$ 对奇素数成立，素数 $2$ 的最小比值为 $1/2$。

**换域、同源与 GRH。** 先扩域到 $\mathbb F_{q^s}$ 再取单位根，总代价所涉域次数满足

$$
s\operatorname{ord}_r(q^s)=\frac{sk}{\gcd(k,s)}=\operatorname{lcm}(s,k)\ge k.
$$

固定 $q$ 的同源若在目标子群上非零，就保留该子群的阶 $r$，从而保留 $k$。[Jao、Miller 与 Venkatesan，定理 1.5、1.6](https://arxiv.org/pdf/0811.0647) 在 GRH 下给出普通曲线固定同源层内的随机规约。若同一层中比例 $\delta$ 的曲线可解，则可用 $\delta^{-1}\mathrm{poly}(\log q)$ 的期望倍数把解法传播到该层。该定理本身不提供改变 $q,r$ 的步骤。

对于式 (6) 的族，显式写出一般扩域元素的完整幂基坐标需要 $\Omega(k\log p)$ 位。以上维数证明限定了完整坐标表示和相应同态目标，不能推出所有隐式计算、只提取一个坐标的办法或一般 ECDLP 的时间下界。

## 7. 改变特征时的一种精确提升限制

若计划先把输入提升到数域 $F$ 上的椭圆曲线 $\widetilde E$，同时使非零 $r$ 阶点成为 $F$ 有理点，令 $D=[F:\mathbb Q]$，$h(j)$ 为 $j(\widetilde E)$ 的绝对对数 Weil 高度。

* 在非 CM 情况，商去该点生成的子群得到定义在 $F$ 上的 $r$ 次循环同源。[Bilu、Parent 与 Rebolledo，命题 4.3、4.4](https://www.numdam.org/item/10.5802/aif.2781.pdf) 给出
  $$
  r\le 10^7D^2(\max\{h_F(\widetilde E),985\}+4\ln D)^2,\qquad
  h_F(\widetilde E)\le h(j)/12+3 .
  $$
  这里 $h_F$ 表示稳定 Faltings 高度，采用所引文献的归一化。
* 在 CM 情况，由 [Silverberg 与 Prasad–Yogananda 的扭点界，见 Clark、Cook 与 Stankewicz 第 3 页](https://arxiv.org/pdf/0907.2499)，若有理扭点群的指数为 $e$，则 $\varphi(e)\le6D$。因 $r\mid e$，有 $r-1\le6D$。

故不能同时要求 $D=r^{o(1)}$、$1+h(j)=r^{o(1)}$ 并保留全局有理的同阶扭点。这个限制不包含单个完备化上的提升、非扭点提升或仅保留某个模同余的构造。式 (1) 和以上限制之间仍有空缺，尤其是大嵌入度时如何避免展开配对所在的域。
