# 每个有限域上能认出的普通曲线数

设 $q=p^a$，$n=3+\lceil\log_2 q\rceil$，$X=\sqrt{n\log_2 n}$。沿用[一般曲线手写上界](joint-windows.md)。本页给出两种检查群阶的办法，估计每个有限域有多少普通曲线同构类通过。检查和通过后的计算都按经典确定性最坏位时间计。检测只用 $q$ 和自行算出的 $N=\# E(\mathbb F_q)$，无需点阶、群阶分解和子群承诺。对通过的曲线，所有 $P,Q$ 都适用。

## 1. 两项计数结论

固定 $0<\rho\le1/2$ 和 $\gamma>0$，为使选择参数方便，取 $\rho,\gamma^2$ 有理。令 $u=\lceil\log_2 n\rceil$，
$$
 h=\lfloor\gamma\sqrt{nu}\rfloor,\quad Y=2^h,\quad
 B=2^{\max(0,\lfloor\rho n-2n/u\rfloor)} .
$$
本页 $Y$ 只表示检查上限，和[时间常数的成本参数](../roadmap/constants.md)中的进制分开。称正整数为 $Y$ 光滑，如果其所有素因子都不超过 $Y$，一也符合。对正整数 $J$，定义
$$
 \mathcal P_J=\{l\text{ 素数}: l\le Y^J,\quad l-1\text{ 为 }Y\text{ 光滑}\},
 \qquad A_J(N)=\prod_{l\in\mathcal P_J}l^{v_l(N)}.
$$
检查条件为 $A_J(N)\ge B$。$J=1$ 时就是通常的光滑部分检查。$J=2$ 时还会认出较大的素数。

**定理 1。** 对 $J=1,2$，可以在 $Y n^{O(1)}$ 位时间与 $n^{O(1)}$ 工作位内计算 $A_J(N)$ 及其分解。通过检查后，原问题的位时间和工作位分别至多
$$
 2^{(\max\{\gamma,\sqrt{12(1-\rho)}\}+o(1))X},
 \qquad 2^{O(\sqrt n)}.                                         \tag{1}
$$
令 $\mathcal S_J(q)$ 为 Hasse 区间内通过检查、满足 $p\nmid q+1-N$ 的不同群阶集合，$\mathcal E_J(q)$ 为这些群阶的 $\mathbb F_q$ 同构类集合。则对所有趋于无穷的素数幂 $q$，
$$
 \boxed{\begin{aligned}
 |\mathcal S_J(q)| &=\sqrt q\,2^{-(\rho/(2J\gamma)+o(1))X},\\
 |\mathcal E_J(q)| &=q\,2^{-(\rho/(2J\gamma)+o(1))X}.
 \end{aligned}}                                                   \tag{2}
$$
这两个式子给出指定检查的上下界。$J=2$ 的下界用 Bombieri–Vinogradov 定理。两种计算和计数均不使用 RH、GRH 或另给的因子分布假设。

取 $\gamma=c=\sqrt{12(1-\rho)}$，用第二种检查得到

| 希望达到的 $c$ | $\rho$ | 同构类数 $q\,2^{-(\kappa+o(1))X}$ 中的 $\kappa$ |
| ---: | ---: | ---: |
| $\sqrt{10}$ | $1/6$ | $1/(24\sqrt{10})$ |
| $3$ | $1/4$ | $1/48$ |
| $2\sqrt2$ | $1/3$ | $1/(24\sqrt2)$ |
| $\sqrt6$ | $1/2$ | $1/(8\sqrt6)$ |

例如第三行的分母是 $4\cdot 3\cdot 2\sqrt2$。这些类数均为 $q^{1-o(1)}$，但在全部同构类中的比例趋于零。[短消去数的旧计数](short-orders.md)还要求点群循环或某些素因子具有很大的嵌入度，本页不施加这些限制。

**附加的预印本依赖。** 若采用 [OpenAI 预印本 The Poisson–Dirichlet law for prime predecessors 定理 1.1](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf#page=3)，则 (2) 对每个固定 $J\ge1$ 都成立。还可用同一预算取 $J=u$，通过的普通曲线同构类数为 $q\,2^{-o(X)}$。这里单独标明预印本依赖，未独立重证它的分布定理。即使采用该结果，也没有得到任意群阶的改进。

## 2. 识别与求解的位成本

$J=1$ 时试除到 $Y$ 即可。这里说明为何 $J=2$ 或 $J=u$ 也只需近似线性于 $Y$ 的代价。用[确定性 Pollard 的 $p-1$ 方法，Źrałek 第 4 节](https://arxiv.org/pdf/0707.4102#page=6)及[短消去数第 8 节](short-orders.md)的公共阶论证。为核对时间指数和存储，给出用于本页的分治形式。

设当前待分整数为 $R\mid N$。试除不超过 $n^6$ 的因子即可处理 $R\le n^6$，剩下假定 $R>n^6$。考察
$$
                         D=(Y!)^n.
$$
它由 $2,\ldots,Y$ 依次排列并重复 $n$ 次，不直接写下。如果 $l\mid R$ 且 $l-1$ 为 $Y$ 光滑，则 $l-1\mid D$，因为各指数小于 $n$。对 $2\le v\le n^6$ 检查 $\gcd(v,R)$ 及 $\gcd(v^D-1,R)$。遇真因子即分裂。若后一公因数为一，当前 $R$ 无所求素因子。否则若一直未分裂，全部 $v^D=1\bmod R$。各次幂按列表顺扫即可。

**分治求阶。** 对单位 $v$，在模 $R$ 的群中求实际的阶，同时核对各素因子上的阶相同，发现差别就分裂。对一段积 $D_1D_2$ 消去的 $v$，先对 $v^{D_2}$ 和前半段求阶 $r$，再对 $v^r$ 和后半段求阶 $s$，得到 $rs$。这是[非互素分块](cyclotomic-blocks.md)的阶公式。遇一直接返回一。到单个因子 $j\le Y$ 时才逐次取幂，找到最小的 $r\le j$ 使 $v^r=1$。逐步计算 $\gcd(v^i-1,R)$，因此若未分裂，各素因子下的阶均相同。每个内部节点只用一次对后半段的顺扫，递归深度 $O(\log(nY))$。每层顺扫的合计长度不超过 $nY$。非平凡叶子的阶之积至多 $R$，故不超过 $n$ 个叶子会用到至多 $Y$ 步的循环。所有阶均不超过 $R$，可按非平凡叶子留一份分解，也可对阶直接试除到 $Y$。这给出 $Yn^{O(1)}$ 的总时间及 $n^{O(1)}$ 位的栈。发生分裂时立即返回，尚未分裂的已完成非平凡叶子阶之积仍不超过 $R$。

**判断未分裂的情况。** 若所有阶都已通过检查，按各素数幂的最大指数选取 $v$ 的相应幂，把这些互素阶元素相乘，得 $g$。其在模 $R$ 及各素因子下的阶相同，等于所见各阶的最小公倍数 $r$。在每个素因子域中所有 $v$ 都在 $g$ 的循环子群内。对 $g^x=v$ 逐个素数幂按位求解，每位至多试 $Y$ 个数，对比较差和 $R$ 取最大公因数。若无分裂，所有素因子上的每一位相同，且在模 $R$ 下也成立。具体地，若下一个模数为 $l$，可以先投影到 $l$ 幂部，再按[底稿的逐次降阶](../paper/algorithm.tex)把当前一位的基点阶变为 $l$。即使 $R$ 有重因子，差在所有素因子下都为零而在 $R$ 下未消失时，仍会产生真因子。

若一直没有分裂，所选 $v$ 生成的群大小至多为 $r$，而 $r$ 至多是 $R$ 的最小素因子减一。若 $R$ 合成，则 $r<\sqrt R$。另一方面，从 $n^6$ 以下的素数取 $j=\lfloor\log(R/2)/(6\log n)\rfloor$ 个相乘，其不同乘积均至多 $R/2$。当 $R>n^{24}$ 时，
$$
 \log\binom{\pi(n^6)}j\ge j\log(\pi(n^6)/j)
               \ge(5/8-o(1))\log R .
$$
这里 $j\ge(3/4-o(1))\log R/(6\log n)$，且 $j\le n$。较小的 $R$ 可在多项式时间直接试除。因此未分裂且所有检查通过时 $R$ 为素数。试除 $R-1$ 到 $Y$ 并比较 $R\le Y^J$，即可判定是否计入。整棵因子树节点数 $O(n)$。这样确实取得 $A_J(N)$，没有枚举到 $Y^J$，也不需要把全部 $Y$ 个因子存在工作带上。

得到的每个入选素数只有 $O(Jh)=o(n)$ 位，对 $J\le u$ 亦然。余下整数 $N/A_J(N)$ 在通过时只有 $(1-\rho+o(1))n$ 位以内。把这些块（按重数计）用于[任意消去数及非互素合并](cyclotomic-blocks.md#2-核算任意消去数及非互素的情况)，得到 (1)。若检查失败，可使用原一般界。对 $\gamma\le\sqrt{12}$，这项检查不增加一般界的主常数。

## 3. 数量上界

先固定 $J$。对一个通过的 $N$，把 $A_J(N)$ 的素因子按重数逐个相乘至首次达到 $B$，得到约数 $B\le D_1<B Y^J$。对充分大的 $n$ 有 $B Y^J<\sqrt q$，这在 $\rho=1/2$ 时也成立。因为长度为 $O(\sqrt q)$ 的区间内这样的 $D_1$ 的倍数至多 $O(\sqrt q/D_1)$ 个，对任意 $0<\sigma<1/2$，
$$
 |\mathcal S_J(q)|\ll\sqrt q\,B^{-\sigma}
         \prod_{l\le Y^J,\ l\text{ 素数}} (1-l^{-1+\sigma})^{-1}.   \tag{3}
$$
取 $\sigma=(u-4\log_2 u)/(2Jh)$。欧拉乘积的对数至多
$$
 O\left((Y^J)^\sigma\sum_{l\le Y^J,\ l\text{ 素数}}1/l\right)
         =O(\sqrt n/u)=o(X).
$$
素数倒数和上界 $O(\log\log(Y^J))$ 可由素数定理逐二进段求和得到。又 $\sigma\log_2 B=(\rho/(2J\gamma)+o(1))X$，得到 (2) 第一行的上界。

## 4. 可用素数的倒数和

记
$$
 \mathcal A=\{l\in\mathcal P_J: 2^{Jh-2h/u}<l\le2^{Jh},\quad l\ne p\}.
$$
需要的估计是
$$
                  H=\sum_{l\in\mathcal A}1/l\gg_J u^{-2}.         \tag{4}
$$
$J=1$ 时仅用素数定理。取 $Jh-2h/u+1\le e\le Jh-h/u$ 内的整数，写 $Z=2^e$，各区间 $(Z/2,Z]$ 互不重叠。有 $\gg h/u$ 个这样的区间，每段素数倒数和 $\gg 1/h$。

**$J=2$ 的证明。** 在每段中令 $w$ 为素数，取
$$
               Z^{1/2-1/(8u)}<w\le Z^{1/2-1/(16u)} .
$$
对每个 $l\in (Z/2,Z]$ 且 $l\equiv1\bmod w$ 的素数，$w$ 和 $(l-1)/w$ 均不超过 $Y$。这是因为
$$
      (2h-h/u)(1/2+1/(8u))<h.
$$
给定 $l$，这样的 $w$ 至多两个，因为三个下界相乘已大于 $Z$。按上面的二进段办法，所有这些 $w$ 的 $\sum 1/(w-1)\gg1/u$。用 [Bombieri–Vinogradov 定理](https://kskedlaya.org/18.785/bombieri.pdf#page=1)在 $Z$ 与 $Z/2$ 两端相减。模数上界小于两端平方根除以对数的任意固定次幂，因为 $\log Z/u\gg\log\log Z$。故按 von Mangoldt 权带重数计，段内的总和是
$$
       \tfrac12 Z\sum_w\frac1{w-1}+O(Z/\log^3 Z)\gg Z/u.
$$
素数高次幂的额外贡献至多 $O(\sqrt Z\log^2 Z)$，因为同一整数至多被两个 $w$ 计入。除以 $2\log Z$ 后，得到 $\gg Z/(u\log Z)$ 个不同的素数。去掉 $p$ 至多损失一个，合计所有段得到 (4)。

**仅在采用预印本时。** 对任意固定 $J$，取 $\delta=1/(2J)$。上述 [PD(1) 预印本定理 1.1](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf#page=3)给出每个足够大的二进段中，对数最大素因子比 $\log P^+(l-1)/\log(l-1)$ 小于 $\delta$ 的素数有 $\gg_J Z/\log Z$ 个。只需取一个支撑在 $[0,\delta)$ 的非负连续函数，其在 PD(1) 最大分量下期望为正，并把两个端点的渐近式相减。正期望可从该文式 (1.1) 直接得到。取有限多个独立均匀变量都落在 $(1-\delta/2,1-\delta/4)$，使剩余总量小于 $\delta/2$，则每段碎片都短于 $\delta/2$。这些素数满足 $P^+(l-1)\le Z^{1/(2J)}\le Y$，故 (4) 成立。这里不需要随 $J$ 一致的收敛速度。

## 5. 群阶的数量下界

取 $k=\lfloor(\rho n-10)/(Jh)\rfloor$。从 $\mathcal A$ 中选 $k$ 个互不相同的素数相乘，所得全部不同乘积记为 $D_2$。它们满足
$$
       B\le D_2\le 2^{\rho n-10}\le\sqrt q/256 .
$$
下界由 $k(Jh-2h/u)\ge\rho n-10-Jh-2\rho n/(Ju)\ge\rho n-2n/u$ 得出。取 $N=q+1+r$，$1\le r\le\lfloor\sqrt q/2\rfloor$。每个 $D_2$ 都有 $\gg\sqrt q/D_2$ 个倍数在此段且 $p\nmid r$。因为 $p\nmid D_2$，在连续倍数中排除的比例至多 $1/p$ 再加一个端点误差。

重复选择同一个素数的有序元组，其倒数质量占比至多
$\binom k2\max_{l\in\mathcal A}l^{-1}/H=o(1)$。因此
$$
  \sum_{D_2}\frac1{D_2}\ge(1-o(1))\frac{H^k}{k!}
             \ge 2^{-(\rho/(2J\gamma)+o(1))X}.                   \tag{5}
$$
最后一步用 $k=(\rho/(J\gamma)+o(1))\sqrt{n/\log_2 n}$ 及 $\log_2 k=(1/2+o(1))\log_2 n$。对一个固定 $N$，来自 $\mathcal A$ 的不同素因子最多有 $n/(Jh-2h/u)$ 个。因此所有可能的 $D_2\mid N$ 至多有 $2^{O_J(n/h)}=2^{o(X)}$ 个。把带重数的倍数计数除以此界，得到 (2) 第一行的下界，而且只用了一个半区间。

## 6. 从群阶到普通曲线同构类

[Schoof 定理 4.6](https://reneschoof.github.io/cubiccurves.pdf#page=12)给出 $p\nmid t$ 且 $t^2<4q$ 时、迹为 $t$ 的 $\mathbb F_q$ 同构类个数 $H(t^2-4q)$。这里 $H$ 取[Schoof 定义 2.1](https://reneschoof.github.io/cubiccurves.pdf#page=5)的无权版本，计入非本原正定二元型。它与 [Lenstra 的类数](https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=7)相差二至六倍，因后者每类按自同构群大小的倒数加权。

由 [Lenstra 命题 1.8](https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=9)，取 $z=4q+1$，所有候选迹的类数都为 $O(\sqrt q\log q(\log\log q)^2)$ 以内。在第 5 节的范围，除至多一个基本判别式 $D_*<-4$ 外，均有 $H(t^2-4q)\gg\sqrt q/\log q$。为覆盖任意素数幂，补充排除这个判别式时的计数。若 $K=\mathbb Q(\sqrt{D_*})$，$\alpha$ 为 $Z^2-tZ+q$ 的根，则 $(\alpha)(\bar\alpha)=(p)^a$。两理想互素，否则公共素理想躺在 $p$ 上，且含 $t$，与 $p\nmid t$ 矛盾。因此 $p$ 在 $K$ 分裂，$(\alpha)$ 只可能是其中一个素理想的 $a$ 次幂。由 $D_*<-4$，单位只有 $\pm1$。所以 $\alpha$ 在共轭和变号以外唯一，最多排除两个迹。两种类数估计的对数损失均为 $o(X)$。由此得到 (2) 第二行。

若采用第 4 节的预印本依赖，令实际检查用 $J=u$。位时间估计仍成立。对每个固定正整数 $J_0$，最终 $\mathcal P_{J_0}\subseteq\mathcal P_u$，故 (2) 的指数损失至多 $\rho/(2J_0\gamma)+o_{J_0}(1)$。先取输入位长趋向无穷，再令 $J_0$ 增大，得到 $q\,2^{-o(X)}$。更明确地，可以在每个足够大的域上选到至少 $q\,2^{-\varepsilon X}$ 个通过的同构类，$\varepsilon>0$ 可任取固定值。此论证不声称存在固定正比例。

## 7. 记录与限制

运行 `sage -python research/test_smooth_part.py` 重算[固定检查](../../../../experiments/ec-dlog/research/test_smooth_part.log)。四个短区间的总长度为 267,402，各用三组小参数检验首个越界约数、带重数的倍数计数及去重。另按短方程与坐标缩放直接枚举 14 个小域的 688 个普通同构类，用约化正定二元型核对 250 个迹的类数。还在 17,888 个正普通迹上检查了固定基本判别式的唯一性。有限检验未使用渐近阈值，没有模拟大规模分裂过程。PD(1) 文稿检查的是 2026 年 9 月 24 日版本，下载稿 SHA-256 为 `4b54d35506a1928022ac21e6d270d30f6533423ddc5990975270a1e39a87bce7`。

**未覆盖的情形。** 这些是能识别的输入族和数量界。譬如 $N$ 是接近 $q$ 的大素数时，两项固定 $J$ 检查都不会通过。上面的证明没有改进这类输入的一般时间主常数。
