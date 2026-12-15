# 用三重指数和在每个域上把剩余块缩到接近四分之一

记 $L=\log q$、$l=\log L$、$S=L^{1/4}l^{3/4}$、$n=3+\lceil\log_2 q\rceil$、$X=\sqrt{n\log_2 n}$。取固定有理数 $0<\tau\le 1/1000$。先运行[群阶低位试验](pair-sampling.md)，各叶块的二进制位长若均不超过
$$
                       \lceil(1/4+5\tau)n\rceil+2,                 \tag{1}
$$
就按[非互素分块](cyclotomic-blocks.md)求离散对数。这里的检查完全确定，不需要给出阶、因子、子群承诺或特定的输入点。

**候选结论。** 对每个充分大的显式有限域，通过检查的普通曲线同构类至少有 $q\exp(-10^9 S)$ 个。对全部通过检查的曲线上的任意两点，求最小非负解或判无解的经典最坏位时间和工作位上界为
$$
          2^{(\sqrt{3+60\tau}+o(1))X},\qquad 2^{O(\sqrt n)} .       \tag{2}
$$
例如取 $\tau=1/2500$ 得到 $\sqrt{3.024}<1.74$。这里不假设 RH 或 GRH。常数 $10^9$ 只用于把下界写成与固定 $\tau$ 无关的形式，起效的域大小仍可依赖 $\tau$。在[固定宽度无零带条件 (Z)](auxiliary-orders.md)下，对每个固定 $\tau$ 还可把数量提升到 $\gg_\tau q$。[使用提取器的后续计数](invariant-sampling.md)给出用曲线本身选择试验时更小的条件常数。

下面将[此前的八分之五估计](hasse-products.md)换成 Harman 使用的三重指数和。保留原来的分拆算法。这里依赖原稿的位复杂度和前述手写引理，尚未全篇形式化。一般大素数群阶不通过 (1)。

## 1. 明确的参数余量

只用到 [Harman，第 284 页引理 3 及第 285 页引理 4](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9137.pdf#page=6)。取
$$
 \begin{gathered}
 j=\lceil1/(2\tau)\rceil,\qquad
 \delta=1/(2^{j+2}-2),\qquad
 \kappa=1/2-(j+1)\delta,\qquad \lambda=1/2+\delta,\\
 \sigma=\min(\tau,\delta)/1000,\qquad \eta=\sigma/100 .
 \end{gathered}
$$
这是指数对 $BA^jB$ 的显式值。从 $(0,1)$ 先取 $B$ 得 $(1/2,1/2)$，迭代 $A$ 后的第一项为 $1/(2^{j+2}-2)$，第二项为 $1-(j+1)/(2^{j+2}-2)$，最后交换并平移。特别地 $0\le\kappa\le1/2$，$1/2\le\lambda\le2/3$。所有常数仅用于证明，算法不产生长度为 $q^\eta$ 的表。

记 $m\sim M$ 表示 $M\le m<2M$。取 $1<x\le Z<2x$、$H\le B$、$B^2 A\le x^{1-\eta}$。对绝对值不超过一的任意两列系数，令
$$
       E=\sum_{h\sim H}\sum_{a\sim A}\sum_{b\sim B}
           u_a v_b\,\mathrm e\big(Zh/(ab)\big),\qquad
              \mathrm e(w)=\exp(2\pi i w).
$$
由上述引理，$|E|\ll x^\eta\sum_{i=1}^4 T_i$。为避免四项根次混用，下表给出 $T_i$ 的对应整幂或实幂。置 $D=2+4\lambda$。

| $i$ | $d_i$ | $T_i^{d_i}$ |
| --- | --- | --- |
| 1 | $2$ | $HA^2 B$ |
| 2 | $2$ | $A^3 B^4/x$ |
| 3 | $D$ | $x^{1+2\kappa}H^{4\lambda}A^{4\lambda-1-2\kappa}B^{2-4\kappa+4\lambda}$ |
| 4 | $D$ | $x^{2\kappa-2\lambda}H^{2\lambda-1}A^{6\lambda-2\kappa}B^{10\lambda+1-4\kappa}$ |

在应用中，$x=q/v$，其中 $1\le v\le q^\eta$。写 $A=q^a$、$B=q^b$、$H=q^h$、$v=q^w$。所选二进段满足
$$
 \begin{gathered}
 1/2-2\sigma\le a\le1/2-\sigma,\qquad
 1/4-2\tau\le b\le1/4-\tau,\\
 h\le a+b-1/2+w+\eta\le b-0.98\sigma .
 \end{gathered}                            \tag{3}
$$
有 $a+2b\le1-\sigma-2\tau<(1-w)(1-\eta)$，引理适用。记 $R_i=\log_q((T_i/(AB))^{d_i})$。逐项有

* $R_1=h-b\le-0.98\sigma$。
* $R_2=a+2b-1+w\le-0.99\sigma-2\tau$。
* $R_3=(1+2\kappa)(1-w)+4\lambda h-(3+2\kappa)a-4\kappa b$。先将 $h$ 放宽到 $b$，再用 $a$ 下界及 $b$ 上界，得
$$
 R_3\le \kappa-1/2+4(\lambda-\kappa)(1/4-\tau)+8\sigma
      =\delta(1-4\tau(j+2))+8\sigma\le -\delta+8\sigma .
$$
* $R_4=(2\kappa-2\lambda)(1-w)+(2\lambda-1)h+
 (2\lambda-2\kappa-2)a+(6\lambda-1-4\kappa)b$。令 $h$ 增至 $b$，再用 $8\lambda-4\kappa-2\ge0$ 及 $2\lambda-2\kappa-2<0$，得
$$
 \begin{aligned}
 R_4&\le 2\kappa-2\lambda+2\eta+
            (2\lambda-2\kappa-2)/2+4\sigma+(8\lambda-4\kappa-2)/4\\
      &=\lambda-3/2+2\eta+4\sigma .
 \end{aligned}
$$

由于 $D<5$，乘回 $x^\eta$ 后仍有
$$
                           |E|\ll AB q^{-\sigma/4}.                 \tag{4}
$$
第三项中 $\delta$ 随 $\tau$ 极快减小。上述推导固定 $\tau$ 后才令 $q$ 趋于无穷，不能在引理隐常数未知时直接把 $\tau$ 换成 $1/\log L$。

## 2. 在区间中取倍数

取[八分之五估计第 4 节](hasse-products.md#4-逐域的短区间估计)中支撑在 $[1/4,1/2]$、质量一的非负函数 $\psi$。若集合 $\mathcal A,\mathcal B$ 落在 (3) 的二进段内，或是 $O(L)$ 个相应段的并，记 $H_A=\sum_{a\in\mathcal A}1/a$，同理定义 $H_B$。则
$$
 \sum_{a\in\mathcal A,b\in\mathcal B}\sum_{r\in\mathbb Z}
   \psi\left(\frac{vabr-q-1}{\sqrt q}\right)
 =\frac{\sqrt q}v\left(H_A H_B+O(q^{-\sigma/5})\right).            \tag{5}
$$
这里 $v$ 是正整数。若要保证迹不被小特征 $p$ 整除，直接让 $v=p$。这使 $N=vabr$ 的迹 $q+1-N$ 模 $p$ 等于一，也保留了指数和中 $h$ 的无权形式。

证明时在固定的 $A,B$ 两段对 $r$ 作 Poisson 求和。除掉 $\sqrt q/v$ 后得到
$$
 \sum_{a,b}\frac1{ab}\sum_{h\in\mathbb Z}
    \widehat\psi\left(\frac{h\sqrt q}{vab}\right)
    \mathrm e\left(-\frac{h(q+1)}{vab}\right).
$$
零频率给出主项。令 $H_*=v ABq^\eta/\sqrt q$，保留所有 $H\le H_*$ 的完整二进段 $H\le|h|<2H$。被略去的尾部按 $|\widehat\psi(u)|\ll\exp(-c\sqrt{|u|})$ 逐项绝对求和，比 $q^{-2}$ 小。将保留项的变换写回积分后，相位中的 $Z=(q+1+t\sqrt q)/v$ 在 $t\in[1/4,1/2]$ 时满足所需区间。令 $u_a,v_b$ 为集合指示分别乘 $A/a,B/b$，正负号由共轭处理。于是各段在除掉 $AB$ 后由 (4) 控制。$O(L^3)$ 个段对及频率段合计给出 (5)。

## 3. 平方自由约数与迹

取 $W=10^{-7}L^{3/4}l^{1/4}$。从
$$
                       (1-\sigma/16)W<\log r'\le W
$$
的左右两个半段，各自只取[辅助偶数第 6 节](auxiliary-orders.md#6-在主问题中的两种取法)合格的素数，排除特征。记 $k_1,k_2$ 为最接近 $(1/2-3\sigma/2)L/W$、$(1/4-3\tau/2)L/W$ 的整数。由左段的 $k_1$ 个不同素数相乘形成 $\mathcal A$，右段的 $k_2$ 个对应于 $\mathcal B$。因 $W/L=o(1)$，充分大的 $q$ 下，所有相交的通常二进段起点均满足 (3)，且
$$
                    ab\ge q^{3/4-2\sigma-2\tau}.                   \tag{6}
$$
每个 $ab$ 唯一确定 $a,b$，其每个素因子至多为 $q^\tau$，均满足[群阶低位试验的范围](pair-sampling.md)。在 (Z) 下要取正比例时改用 $W=\sigma L/100$，同样满足这些条件。

按[两组素数的倒数和](hasse-products.md#2-两个不等长的整数集合)，每半段可取素数的倒数和至少为 $c_0\sigma$，其中 $c_0>0$ 为绝对常数。无重复抽样的概率趋于一，故
$$
       H_AH_B\ge(1-o(1))(c_0\sigma)^{k_1+k_2}/(k_1!k_2!).
$$
每个 $N\le 2q$ 最多有 $2L/W$ 个所选区间内的不同素因子。固定 $v$ 后，表示 $N=vabr$ 的重数至多 $2^{2L/W}$。不作零点假设时 $k_1+k_2\le2\cdot10^7(L/l)^{1/4}$，其阶乘的对数至多 $(k_1+k_2)l$。$\log(1/(c_0\sigma))$ 对固定 $\tau$ 为常数，故
$$
                   H_AH_B\,2^{-2L/W}\ge\exp(-10^8 S) .             \tag{7}
$$
在 (Z) 的另一取法下这个量有只依赖 $\tau$ 的正常数下界。

先取 $v=1$。用 (5)、(7) 及 $\psi$ 有界性，得到至少 $c_1\sqrt q\exp(-10^8 S)$ 个不同整数 $N$。若 $p>\exp(2\cdot10^8 S)$，删掉 $O(\sqrt q/p+1)$ 个非普通迹即可。否则以 $v=p$ 重做，仍有 $v\le q^\eta$，得到至少 $c_1\sqrt q\exp(-3\cdot10^8 S)$ 个普通迹。在 (Z) 的正比例计数中，按 $c_1(\tau)\sqrt q$ 的下界将特征阈值换成充分大的固定常数即可。

## 4. 时间与分位数

去掉[未分开的群阶](pair-sampling.md#4-对整个区间同时计数)，其个数至多 $\sqrt q\,2^{-X/8}$。对每个其余的群阶用 $M=ab$ 作证明中的约数。由 (6)，每一叶块至多
$$
             N q^{-3/4+2\sigma+3\tau}\le 2q^{1/4+5\tau}.
$$
这些群阶通过 (1)。按[普通迹的类数下界](hasse-products.md#6-正比例的普通迹对应正比例的曲线)，除去 $O(q^{1/8+o(1)})$ 个例外后，每个迹至少给出 $\sqrt q/L^{O(1)}$ 个普通同构类。该界直接来自该节的有限 Euler 乘积和素数倒数和界。故无条件数量至少为 $q\exp(-10^9 S)$。固定正比例的迹可用该节的二阶矩得到固定正比例的同构类。选择每块的参数按实际位长或统一按 (1)，并顺序处理全部块，得 (2)。前置试验只用 $2^{(1/2+o(1))X}$ 位时间和多项式空间。

还可把极限写成分位数。给定 $q$，令 $J_q=\lceil q\exp(-10^9 S)\rceil$。对每条普通曲线用同一低位试验，按最大叶块位长从小到大排列，取第 $J_q$ 个值为 $b(q)$。对每个固定 $\tau$，最终都有 $b(q)\le (1/4+5\tau)n+3$。因此
$$
                 \limsup_{q\to\infty} b(q)/n\le1/4 .
$$
对这前 $J_q$ 个类，使用实际块长的同一程序有 $c\le\sqrt3$。这个论断不要求计算排序，也不提供对 $b(q)/n-1/4$ 的显式衰减率。要对单条曲线按给定常数作有限检查，可以直接用 (1) 的固定 $\tau$ 版本。
