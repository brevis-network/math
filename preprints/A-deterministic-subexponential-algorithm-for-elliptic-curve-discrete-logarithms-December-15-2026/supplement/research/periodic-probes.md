# 用两个周期和处理未知点阶

本节把一般输入化成两个周期和以及一类带平移的前缀和。构造不要求点阶为素数，也不要求输入重复素因子的分解。周期和的计算成本尚须另证，文末明确列出接口。求和中的可变下标只有一个乘积 $ij$、一个一次项和常数。下文沿用[原稿](../paper/algorithm.tex)的输入和[交错幂矩](divisor-probes.md)的记号，令 $q=p^m$，$N=\# E(\mathbb F_q)$，$t=q+1-N$，$n=3+\lceil\log_2 q\rceil$，$X=\sqrt{n\log_2 n}$，$s=\lceil\sqrt n\rceil$。为突出新步骤，下面取 $p\ge5$。特征二、三可以直接调用[既有的有理提升候选界](README.md)，时间常数至多 $\sqrt6$。

## 1. 需要处理的消去数

先由 Schoof 算出 $N$，按原稿处理特征主分量，试除所有不超过 $2^s$ 的素数，逐素数幂恢复对数和基点阶。检查每个消去数也消去目标，失败即拒绝。若 $t\ne2$，在余下部分反复取与 $q-1$ 的最大公因数并除去。这些块逐个整除 $\gcd(N,q-1)$，因而至多 $|2-t|\le 2\sqrt q+2$。可用[不要求块互素的逐步规约](short-orders.md#1-只输入曲线和点的算法)以及[短块时间核算](cyclotomic-blocks.md#2-核算任意消去数及非互素的情况)求解，时间常数至多 $\sqrt6$。所有这些块的乘积与最后的剩余整数互素。若 $t=2$，暂保留整个大素数部分。

剩余问题有以下两种类型。每次仍将当前输入点记作 $P,Q$，共同消去数记作 $M$，基点真阶记作 $r$。
$$
\begin{array}{ll}
 \mathrm{I}. & (M,q-1)=1,\\
 \mathrm{II}.& t=2,\quad M\mid q-1,\quad J=(q-1)/M,\quad(M,J)=1 .
\end{array}                                                        \tag{1}
$$
此时 $M$ 奇，$p\nmid M$，$M\le N<2^n$。$M=1$ 或 $P=O$ 直接处理，亦可先枚举 $1\le r\le 1000(n+1)^2$，命中时直接确定最小解或拒绝。以下设真阶超过这个界。所有返回的候选都在原群中核验。

**找到一个真因子时。** 若 $1<a<M$ 且 $a\mid M$，把 $a,M/a$ 分解到一组两两互素的整数基上。具体地，对两个不同且有公共因子的基数，改用它们的最大公因数和两个商，删除一并合并相同底数，同时维护输入中各数的指数。不同基数的乘积每步至少减半。于是
$$
                         M=\prod_j b_j^{e_j},\qquad e_j\ge1 .
$$
投影时将两点同乘 $M/b_j^{e_j}$，它在相应分量可逆。若 $e_j\ge2$，用 $e_j$ 个相同块 $b_j\le\sqrt M$ 逐步处理，亦在 $\sqrt6$ 以内。若 $e_j=1$，递归处理 $b_j$，两种情形 (1) 中原有的条件均保留。因 $a$ 是真因子，按重数计算至少分成了两块。以整数的素因子重数作预算，分裂树有 $O(n)$ 个结点。分量之间按基点实际阶合并。对相继处理的不互素块，若先求得模 $r_1=\operatorname{ord}([b]P)$ 的解 $x$，再求 $[j]([r_1]P)=Q-[x]P$，则 $x+r_1j$ 为最小解，真阶为 $r_1\operatorname{ord}([r_1]P)$。因此无须按递归层数重复求阶。

## 2. 周期归一化

令 $\mathcal O$ 为剩余域是 $\mathbb F_q$ 的未分歧 $p$ 进整数环。将输入域的首一不可约定义式作任意首一整提升即可给出一组幂基。任意提升光滑方程系数。$P$ 有唯一的 $M$ 扭点提升 $\widetilde P$，其阶仍为 $r$。事实上 $[M]$ 的微分为单位，故核在每个这样的点上是单根，约化在素于 $p$ 的扭点上单射。具体求法是以横坐标为局部参数，方程对纵坐标的偏导是 $\psi_2(P)\ne0$。再用方程 $\psi_M=0$ 联合 Hensel 提升，后式沿曲线是单零点，因为 $[M]$ 可分，见 [Stange 定理 4.6](https://arxiv.org/pdf/0710.1316#page=24)。用倍增递推同时求值和求导，每步只需 $O(\log M)$ 个环运算，分母 $\psi_2$ 为单位。取[约数恢复引理](divisor-probes.md)的 $D=2^{2s}$ 及精度 $p^R$，总位成本为 $2^{O(\sqrt n)}$。

写 $W_z=\psi_z(\widetilde P)$，$z\in\mathbb Z$，规定 $W_1=1$。对奇数 $r$，存在 $\gamma_r\in\mathcal O^*$ 满足
$$
              W_{z+rh}=\gamma_r^{2hz+rh^2}\,W_z.                      \tag{2}
$$
由 [Akbary、Bleaney 与 Yazdani 的定理 1.12 及推论 4.4](https://www.cs.uleth.ca/~akbary/ABY.pdf#page=7)，在特征零分式域上可写成 $b^{h^2}a^{hz}W_z$，其中 $b^2=a^r$。也可令 $h=1$，分别用 $z=1,2$ 确定乘子，再由奇性得到此平方关系。$a=W_{r+2}/(W_2W_{r+1})$、$b=W_{r+1}/a$ 均为单位。取 $\gamma_r=b a^{-(r-1)/2}$，则 $\gamma_r^2=a$，$\gamma_r^r=b$。同样，以 $M$ 代替 $r$ 求得可计算的 $\gamma_M$，由 (2) 有
$$
              \delta=M/r,\qquad \gamma_M=\gamma_r^\delta .             \tag{3}
$$
这些式子允许 $r<M$，算法从未使用未知的 $r$ 计算 $\gamma_M$。

目标是找到单位 $c$ 满足 $c^M=\gamma_M^{-1}$。只需先模 $p$ 求，再作单根提升。以下用横线表示约化。

* 类型 I 可直接取 $\bar c=\bar\gamma_M^{-M^{-1}\bmod(q-1)}$。
* 类型 II 先按[自配对](self-tate.md#1-配对约定和实际求值)算 $g=\tau_M(P,P)$，以 [Bruin 的完美性](https://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf#page=5)为依据。用[短乘法字符](short-characters.md)求 $e=\operatorname{ord}g$。有 $e\mid r$。若 $1<e<M$ 即可分裂。若 $e=M$，则 $r=M$，求 $g^x=\tau_M(Q,P)$ 并核验 $[x]P=Q$ 即可。若 $e=1$，必有 $r<M$。确实，若 $r=M$，$P$ 将生成整个阶为 $M$ 的分量，且在 $E(\mathbb F_q)/ME(\mathbb F_q)$ 中也生成商群，完美性使 $g$ 的阶为 $M$。
* 对类型 II 余下的 $e=1$，另求 $e'=\operatorname{ord}(\bar\gamma_M^J)$。由 (3) 得 $e'\mid r$。若 $e'>1$ 已有真因子。若 $e'=1$，则 $\bar\gamma_M^J=1$，故取 $\bar c=\bar\gamma_M^{-M^{-1}\bmod J}$ 即可，$J=1$ 时取一。这里未使用周期乘子等于某个配对值的附加公式。

令
$$
 a_z=c^{z^2}W_z,\qquad \xi=\gamma_r c^r .
$$
由 (2)、(3) 有
$$
 \xi^\delta=1,\qquad a_{z+rh}=\xi^{2hz+rh^2}a_z,\qquad
 a_{z+M}=a_z,\qquad a_{-z}=-a_z,\qquad a_1=c.                         \tag{4}
$$
类型 I 下 $\xi=1$，因为 $p\nmid\delta$，约化保留其阶，而 $(\delta,q-1)=1$。类型 II 一般只能使用 (4) 中的 $M$ 周期。

## 3. 两个和足以检测短周期

在 $\mathcal O$ 中定义
$$
    F_1(i)=\sum_{j=0}^{M-1} a_{ij+1},\qquad
    F_2(i)=\sum_{j=0}^{M-1} a_{ij+1}a_{ij-1}.                          \tag{5}
$$
每个和只依赖 $\gcd(i,M)$，因为 $ij\bmod M$ 恰遍历这一公因数的全部倍数，每个出现公因数次。由奇性与平移，$F_1(1)=0$，$F_1(0)=Mc$ 是单位。分别对 $F_1,F_2$ 使用[约数恢复引理](divisor-probes.md)。类型 I 只需 $F_1$。

**命题。** 如果 $1<r<M$，上一步必定返回一个真因子。

设 $l=\operatorname{ord}\xi$。若 $l<\delta$，由 (4) 得 $F_1(rl)=Mc$，而 $1<rl<M$。故无真因子时应成立的式 (7) 被违反。以下只需考虑 $l=\delta>1$，$\bar\xi$ 也是本原 $\delta$ 次单位根。

若 $(r,\delta)=1$，则
$$
                     F_1(r)=cr\sum_{h\bmod\delta}\xi^{rh^2+2h}
$$
为单位。为看清这一点，把和乘以指数全部取负的和，再令两下标相差 $d$。内和为 $\sum_k\xi^{2rdk}$ 乘一个单位，只有 $d=0$ 贡献 $\delta$。因此仍由 $F_1$ 得到真因子。

若 $(r,\delta)>1$，取一个同时整除两者的素数 $\ell$，只供证明用。写 $v_y=a_{y+1}a_{y-1}$。由 (4)，
$$
                 F_2(r)=-c^2 r\sum_{h\bmod\delta}\xi^{2rh^2}
$$
仍为单位。这次两和之积为 $\delta\gcd(r,\delta)$，因为 $\delta\mid4rd$ 时 $\delta\mid rd$ 且 $\xi^{2rd^2}=1$。另一方面，取 $h=\delta/\ell$，则 $\delta\mid rh^2$，有
$$
           v_{y+M/\ell}=\xi^{4hy+2rh^2}v_y=\xi^{4hy}v_y .
$$
$\ell^2\mid M$，故乘子在这个平移轨道上固定。$\ell\nmid y$ 时它是非平凡的 $\ell$ 次单位根，轨道总和为零。因此
$$
               F_2(\ell)=\ell\sum_{\ell\mid y\bmod M} v_y
                          =\ell F_2(1).                               \tag{6}
$$
若 $F_2(r)\not\equiv F_2(1)\bmod p^{n+2}$，已有所需结论。否则 $F_2(1)$ 是单位，而 $v_p(\ell-1)<n+2$，再由 (6) 得 $F_2(\ell)\not\equiv F_2(1)\bmod p^{n+2}$。两种情况都不容许缺少真因子。此处的高精度也处理 $\ell\equiv1\bmod p$。

## 4. 没有真因子时恢复最小解

现在 $r=M$，且由第二节只剩类型 I。约数恢复引理给出
$$
                F_1(i)\equiv Mc\,1_{M\mid i}\pmod p .                \tag{7}
$$
下面只在原有限域计算。令 $\lambda=q-1$，$\eta M^2\equiv1\bmod\lambda$。对任意非零 $M$ 扭点 $T$ 计算
$$
        \phi(T)=\left(\frac{\psi_\lambda(T)}{\psi_{\lambda+M}(T)}\right)^\eta,
                \qquad \phi(O)=0.                                    \tag{8}
$$
因 $\lambda$ 在 $M$ 扭点上可逆，分子分母均非零。由 (4) 的 $M$ 周期，$\bar c=\phi(P)$。由[复合公式的推导](../notes/prefix-identity.md#2-完美周期归一化)，对所有整数 $z$ 都有 $\phi([z]P)=\bar c^{z^2}\psi_z(P)=\bar a_z$。这里以任意奇合数 $M$ 代替素数阶，唯一所需条件是 $(M,\lambda)=1$。

若 $Q=[x]P$，$0\le x<M$，由 (5)、(7) 有
$$
 \boxed{\sum_{0\le i<H}\ \sum_{0\le j<M}
   \phi([ij+1]P-[j]Q)=M\bar c\,1_{x<H}},\qquad 0\le H\le M .           \tag{9}
$$
对 $H$ 二分即可求出 $x$。若无成员承诺，只需确保算法对任意输入有定义，并且任何输出经原群核验。下面求和所用网公式只需在有解时等于 (9)，对其余输入也仅在非零 $M$ 扭点处使用 (8)。因此不依赖预先的成员判定。实际上类型 I 的有理 $M$ 扭点群循环，这个额外事实并非算法所需。

## 5. 条件和边界

求和部分只需得到 $F_1,F_2$ 的式 (2) 截断，以及式 (9) 的原域值。不用知道这些和的逐点值。其余各步的候选时间常数至多 $\sqrt6$，工作位 $2^{O(\sqrt n)}$，不使用 GRH。短块、短乘法字符与有限域分解的界沿用所引手写论证。这里的归约并没有单独改进一般曲线的时间界。下一步要估计[乘积下标引入的三次相位](cubic-convolution.md)。
