# 允许少量例外域时可以进一步缩短整数块

本篇限于 $q=p$ 和 $q=p^2$，两种域各自计数。仍给定显式有限域、光滑曲线和任意两点，算法自行计算群阶。沿用[逐对分拆](pair-sampling.md)的试验及[非互素分块](cyclotomic-blocks.md)的恢复方法。

## 1. 不用零点假设的两端

固定有理数 $2/5\le\alpha\le1/2$ 和 $0<\lambda\le1$。在 $q\in[Z,2Z]$ 中，记
$$
 \begin{aligned}
 L&=\log Z,\quad l=\log L,\quad V=L^\alpha l^{1-\alpha},\\
 A&=L^{3\alpha/2}l^{1-3\alpha/2},\qquad
 S=L^{1-3\alpha/2}l^{3\alpha/2},\qquad
 B=L^{1-\alpha/2}l^{\alpha/2}.
 \end{aligned}
$$
有 $AS=L l$、$B^3=L^2 S$、$A\le B$、$S\le V$。令 $\kappa=(1-3\alpha/2)/\lambda$。

**候选定理。** 对 $a=1,2$ 分别成立。除去 $O_\lambda(Z^{1/a}\exp(-2S))$ 个 $q=p^a$，每个剩余域都至少有
$$
                       q\exp(-(\kappa+o(1))S)                    \tag{1}
$$
个普通同构类通过一项确定性检查。对所有通过的输入，包括例外域中通过的输入，检查及求解的位时间是 $\exp(O_\lambda(V))$，只需 $n^{O(1)}$ 工作位。两件事都不使用 RH、GRH 或素数前驱预印本。特别地，

* 取 $\alpha=2/5,\ \lambda=1$，则 $S=V$，得到 $L_q[2/5,O(1)]$ 时间以及 $q\exp(-(2/5+o(1))V)$ 个普通同构类。这里按 $L_q[1/2,c]$ 计的常数为零。
* 取 $\alpha=1/2$，对任意固定目标 $c>0$，可以选很小的固定 $\lambda$，在 $2^{(c+o(1))X}$ 时间和多项式工作位内认出并处理至少 $q\exp(-O_c(L^{1/4}l^{3/4}))$ 个普通同构类。此时要用下文单列的较短试验表。计数中的隐常数可以随 $c$ 变大。

与[逐域计数](hasse-products.md)相比，这里可以把剩余各个块的位长都压到 $o(n)$ 范围。代价是允许例外域，也不能取代未通过检查时的一般界。

## 2. 用什么参数试验

以 $u=\lceil\log_2 n\rceil$ 定义整数
$$
              V_2=\lceil n^\alpha u^{1-\alpha}\rceil,\qquad
              B_2=\lceil n^{1-\alpha/2}u^{\alpha/2}\rceil .
$$
在本节固定的二进段中 $(\log 2)V_2=(1+o(1))V$，$B_2$ 与 $B$ 也有相同的对应关系。按[群阶试验第 2 至 3 节](pair-sampling.md#2-遇到其他因子或重数怎么办)取 $b=\lceil n/400\rceil$、$r=\lceil C_1 V_2\rceil$、奇数表上限和三元组数均为 $U=2^r$，其中 $C_1=1000+\lceil10/\lambda\rceil$。通过条件是每一块均至多 $2C_2 B_2$ 位，取 $C_2=1000+\lceil100/\lambda\rceil$。所有常数和有理幂取整均可用整数运算计算。

令 $\mathcal P$ 为满足
$$
     (1-1/l)\lambda A<\log r'\le\lambda A
$$
且具有下述性质的素数 $r'$。至少有 $\sqrt{r'}\exp(-o(V))$ 个中心 Hasse 区间内的偶数，其全部素因子不超过 $U$。这里具体取[辅助偶数第 1 节式 (1)](auxiliary-orders.md#1-两种光滑性上限)满足下界的非例外素数，按 $\log r'$ 的大小所在二进段取参数。由于
$$
          200(\lambda A)^{2/3}(\log(\lambda A))^{1/3}
                \le 200\lambda^{2/3} V,\qquad
             (\lambda A)^{1/3}l^3=o(V),
$$
上述要求成立。这份素数集合只用于计数。按完整二进段求和得到
$$
                         H_0=\sum_{r'\in\mathcal P}1/r'\gg1/l .
$$
$\log r'/V\to\infty$ 且 $r'<q^{1/1000}$。第 1 节的三元组计数及有限二阶矩证明给出，不能同时分开全部不同 $\mathcal P$ 素因子对的 $N$ 至多
$$
                      \sqrt q\exp(-(C_1-o(1))V).                   \tag{2}
$$
这里只改用实际的 $\exp(-o(V))$ 成功比例。原证明中低位周期和素数对的个数乘积仍至多 $q^{1/20}$，原先 $2^{\lceil n^{2/3}\rceil}$ 的下限不再需要。

## 3. 乘到指定大小时停下

从 $\mathcal P$ 中按 $1/(r'H_0)$ 独立抽取，乘积的对数首次达到 $L-C_2B$ 时停下，得到 $D$。则
$$
        L-C_2B\le\log D\le L-(C_2-1)B,\qquad
                 k\sim L/(\lambda A),                             \tag{3}
$$
其中 $k$ 是抽取次数。末次步长不超过 $\lambda A\le B$，这就是 $A\le B$ 的用途。这种停止规则无须抽样和的方差小于 $B^2$。

由每个素数的概率上界和最大可能次数，遇到重复素数的概率为 $o(1)$。按 $k$ 和 $D$ 的二进段分组，必有一组不含重复的抽样序列，其总概率至少为 $L^{-O(1)}$。记其中不同乘积的集合为 $\mathcal D$，所在段为 $[D_0,2D_0)$，每个乘积至多有 $k!$ 种顺序。因而
$$
             H=\sum_{D\in\mathcal D}1/D
             \ \ge\ L^{-O(1)} H_0^k/k!
             \ \ge\ \exp(-(\kappa+o(1))S).                        \tag{4}
$$
这是因为 $\log k=(1-3\alpha/2+o(1))l$，而 $k\log l=o(S)$。不需要逆向证明任一指定顺序在该位置首次过界。

## 4. 从大约数到不同的群阶

置 $R=Z/D_0$，故 $\log R\ge(C_2-1)B$。可以把[短区间估计第 3 至 4 节](short-intervals.md#3-自由因子的估计)的证明直接用于 (3) 的集合。下面列出各个损失。用
$$
 P_D(t)=\sum_{D\in\mathcal D}D^{-1-it},\quad
 Q(t)=\sum_{R/4<v\le4R}v^{-1-it},\quad
 I(t)=\int_{R/4}^{4R}v^{-1-it}dv .
$$
在 $|t|\le Z^{3/4}$ 上有
$$
  |Q(t)-I(t)|\ll\exp(-(\log R)^3/(200L^2)),\qquad
            \int_{-Z^{3/4}}^{Z^{3/4}}|P_D(t)|^2dt\ll H L.
$$
第一项来自和与积分比较、一次分部求和与 [Ford 定理 2](https://arxiv.org/pdf/1910.08209#page=4)，第二项只需 $D_0>Z^{3/4}$ 和 (4) 中 $H$ 的定义。

以 $\eta=1/(32\sqrt Z)$，取非负光滑函数 $\psi$ 支撑在 $(1,2)$ 且积分为一。在 $z\in[\log Z,\log(2Z)+\eta]$ 上比较
$$
       F(z)=\frac1\eta\sum_{D\in\mathcal D}\frac1D
           \sum_{R/4<v\le4R}\frac1v\,\psi((\log(Dv)-z)/\eta)
$$
及其内和改为关于 $dv/v$ 的积分后的值 $H$。用 Plancherel 时，应在整个实轴上将 $F$ 减去积分版本，再把平方积分限制到此段。高频用 $\widehat\psi$ 的衰减，得到
$$
 \int_{\log Z}^{\log(2Z)+\eta}|F-H|^2 dz
 \ll H L\exp(-(C_2-1)^3 S/100)+H^2 Z^{-1}.
$$
其中用到了 $B^3=L^2 S$。由 (4)，$F<H/2$ 的部分长度为 $O_\lambda(\exp(-3S))$。

每个 $q$ 取 $[\log q,\log q+\eta/4]$。素数平方的这些段互不相交，素数的段最多重叠 $O(\sqrt Z)$ 次。整段都坏的域数量符合第 1 节的例外估计。其余域取段内任一好点，得到 $\gg\sqrt q H$ 个带重数的 $N=Dv$，均满足 $0<N-q-1<\sqrt q/2$，因 $q=p$ 或 $p^2$，自动是普通迹。每个 $N$ 中来自 $\mathcal P$ 的不同素因子至多 $O_\lambda(L/A)$ 个，故重数至多 $2^{O_\lambda(L/A)}=\exp(o(S))$。去重后删掉 (2) 的例外，剩余至少 $\sqrt q\exp(-(\kappa+o(1))S)$ 个普通群阶。由[类数估计](smooth-part.md#6-从群阶到普通曲线同构类)，得到 (1)。

## 5. 位成本和第二种试验表

对上节剩余的 $N$，每个块至多含 $D$ 的一个不同素因子。故最大块不超过 $N\exp(\lambda A)/D$，其对数不超过 $(C_2+1)B+O(1)$，必定通过位长检查。分拆成本至多 $2^{2r}n^{O(1)}$，所有块按[原稿多项式工作位的消去数推论](../paper/orders.tex)和非互素合并，时间的对数至多
$$
 O_\lambda(\sqrt{B\log B}+\log n)=O_\lambda(V),
$$
最后一式等价于 $1/2-\alpha/4\le\alpha$，在 $\alpha=2/5$ 时取等。故在这个范围内每个工作带均只需多项式位数。程序不需要知道计数时选取的 $Z$。

若 $\alpha=1/2$ 且目标为任意固定正数 $c$，取有理 $0<c'<c$，令 $r=\lfloor c' V_2/2\rfloor$。选有理 $0<\lambda\le1$ 使 $200\lambda^{2/3}<c'/2$，仍令 $C_2=1000+\lceil100/\lambda\rceil$。第 2 节的可用素数数量不变，式 (2) 的 $C_1$ 换成 $c'/2$。这时 $V/S\to\infty$，所以删去例外仍不影响 (1)。剩余块的求解时间对数为 $o(V)$，总时间的主常数至多 $c'$。此处 $c'$ 和 $\lambda$ 都固定，不据此推出同一密度与 $c=0$ 同时可取。

这些结果只降低有明确群阶检查的族的时间常数。对不能分拆的大素数群阶，仍没有一般性改进。
