# 嵌套模数下的最短壳权

[上一节的秩估计](shell-rank.md)在实际高度给出两个可能区间。对有适当约数链的模数，可以由小到大消去每层的小区间。这里给出最短前缀的两参数一致估计，适用于一组可直接用于主算法的进制。

## 1. 从小模数提升

让 $B$ 取大于一的奇数，$A^2\equiv-1\pmod B$，特征为零或 $p\nmid2B$。在每个约数 $b>1$ 处仍用同一 $A$ 作标号。为避免标签重排的混淆，写
$$
         V_{z,b}=\sum_{r+As\equiv z\bmod b}T^{r^2+s^2}.
$$
记 $U_h(b),S_h(b),N_h(b),m_h(b)$ 分别为乘积空间、消失阶集合、泛函核的消失阶集合和最短表的末序号。按原标签求和有
$$
               V_{z,b}=\sum_{w\equiv z\bmod b}V_{w,B}.
$$
因此 $U_h(b)\subseteq U_h(B)$，且大模数的值泛函作用于小空间恰为小模数值泛函的 $(B/b)^h$ 倍。特别地
$$
 S_h(b)\subseteq S_h(B),\qquad N_h(b)\subseteq N_h(B),\qquad
                         m_h(b)\le m_h(B).                       \tag{1}
$$
最后一个不等式用到倍数在系数域可逆。由固定模数的极限，$D_b\le D_B$。也可直接看次数公式。

## 2. 一致下界

设 $\varphi(B)\ge\eta B$，$\eta>0$ 固定。考虑
$$
              b_1\mid b_2\mid\cdots\mid b_t=B,
      \qquad 1<b_1<b_2<\cdots<b_t,\qquad b_1\le C_0.
$$
令 $R=\max(\{1\}\cup\{D_{b_{i+1}}/D_{b_i}:i<t\})$。若
$$
            R\frac{\log(3B)}{\log\log(3B)}=o(h),
$$
则在 $B\to\infty$ 时
$$
  \boxed{\quad
      hD_B-O_\eta\left(D_B\frac{\log(3B)}{\log\log(3B)}\right)
                   \le m_h(B)\le hD_B .\quad}                    \tag{2}
$$
这里允许域的特征随 $B$ 变化，只要求上述互素条件一直成立。对固定 $C_0$，从多大的参数起成立可以依赖 $C_0$。

**证明。** 每个 $b_i$ 都有 $\varphi(b_i)/b_i\ge\eta$。令 $j=\lfloor(h-1)/2\rfloor$。由[前文式 (8)](shell-rank.md)可取整数 $L\ll_\eta\log(3B)/\log\log(3B)$，使每个 $S_j(b_i)$ 在 $[0,jD_{b_i}]$ 内至多缺 $LD_{b_i}$ 个整数。必要时取不超过 $B$ 的所有参数对应上界的最大值，量级不变。于是 $N_h(b_i)$ 至少覆盖
$$
              [2LD_{b_i},\ (2j-2L)D_{b_i}]\cap\mathbb Z .
$$
由假设，最终 $j\ge L(1+R)$。因此相邻区间相接或重合，由 (1) 全都在 $N_h(B)$ 内。第一个区间的左端至多 $2L\max_{b\le C_0}D_b<h$。而 $[0,h-1]$ 中每个整数都在 $N_h(B)$。取一份 $V_{0,B}-V_{1,B}$，其余混乘 $V_{0,B}$ 与 $V_{1,B}$ 即可，原标签一有首项 $T$。故 $N_h(B)$ 从零连续覆盖到 $(2j-2L)D_B$。最短末序号不属于这个核的阶集合，由 $2j\ge h-2$ 得 (2)。

## 3. 对主算法的一项具体限制

取固定素数 $l\equiv1\pmod4$，$B=l^v$。由模 $l$ 的平方根逐次提升得到 $A^2\equiv-1\pmod B$，每次使用 $2A\not\equiv0\pmod l$。取 $b_i=l^i$，$R$ 有固定上界。这里 $J_2(B)=B^2(1-l^{-2})$ 且 $(\varphi*\varphi)(B)=O(vB)$，所以
$$
 h\gg\frac{\log B}{\sqrt{\log\log B}}
     \quad\Longrightarrow\quad
          m_h(B)=\left(\frac{1-l^{-2}}{16}+o(1)\right)hB^2 .       \tag{3}
$$
例如 $l=5$ 时系数为 $3/50$。此处 $\gg$ 表示有固定正比例的下界，已经足以推出 (2) 的小量条件。

对原来的 $n,X,d,g$，取 $l=5$，若系数特征为五则取 $l=13$。本节只讨论奇特征。选择最小的 $v$ 使 $B=l^v\ge 2^{\lceil n/\lceil\sqrt n\rceil\rceil}$，则 $\log B=\Theta(\sqrt n)$，$B^{\lceil\sqrt n\rceil}>2^n$ 可通过等号时多乘一次 $l$ 保证。令 $Y=B^g$。每层仍以 $Q=r^2+s^2$ 和输出 $r+As$ 作数位，可取 $0\le A<B$。第 1 节的系数表由[射影次数](shell-geometry.md)和[消元](shell-cutoff.md)构造，所有额外局部费用和顶位上限仍是 $B,n$ 的固定次多项式。原算法的奇偶处理不需要 $A$ 为偶，因为每层仍有系数为一的 $r$。

针对有 $\Theta(d)$ 个长轴同时活动的分支，若每个长轴作完整 $2g$ 层提升，每层独立使用从零开始的等权恢复表，并按前缀长度计频率，则各层 $h\gg\log B/\sqrt{\log\log B}$。由 (3) 得
$$
              \prod_{j<2g}(m_{h_j}(B)+1)=Y^{4+o(1)} .
$$
因此在这批进制上，即使把一般模形式的上界替换成每层真正最短的前缀，仍然不会降低主常数。这里没有说每个壳号都必须有非零权，没有限制非连续提取、跨层联合方法或直接计算带权和。也没有证明对于任意 $B=A^2+1$ 都有 (2)。特别是当 $B$ 本身是大素数时，没有上述约数链。

## 4. 小参数复核

[程序](../../../../experiments/ec-dlog/research/test_shell_divisors.py)先用两种表示核对八个模数上的 $3\,208$ 个整数对。另对 $B=125,625,3125,169,2197,289,841$，由有限阶表直接找能在单位尖点上分离的标签列。这一步对每个样例给出一组显式选择，与前文的随机存在性证明分开。程序还对特征 $3,7,6569$ 在一到五个坐标上核对 $5\mid25$ 的核空间阶包含关系。[记录](../../../../experiments/ec-dlog/research/test_shell_divisors.log)中 $B=25,h=3$ 的最短末序号在特征三为 $68$，后两种特征为 $69$。一致的首项估计并不要求每个有限值都相同。

[局部形式化](../../../../lean/ec-dlog/research/ShellRank.lean)含有限扩张没有严格中间域时任意两个线性空间的乘积维数界、中心和集覆盖、相邻区间重合、末序号损失以及若干整数恒等式。尖点几何、特化和概率估计仍为手写证明。
