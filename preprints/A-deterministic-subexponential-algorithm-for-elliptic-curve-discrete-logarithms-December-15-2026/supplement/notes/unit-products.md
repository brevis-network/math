# 模 $3^s$ 的单位如何写成短奇数的乘积

令 $Y=3^m$，$\varphi$ 为 Euler 函数，$\tau$ 为正约数个数函数。下述构造只用整数运算。它先写出若干分圆多项式值的乘积，再逐块改动自变量。每次改动保留已经匹配的三进位。输出中只出现正整数因子。

**统一引理。** 设 $N$ 是不被 $3$ 整除的无平方因子偶数，$F=\varphi(N)$。令正整数 $L,m$ 满足

$$
8LF\le N,\qquad m\ge8NF. \tag{1}
$$

若 $1\le s\le Lm$，$x\in(\mathbb Z/3^s\mathbb Z)^\times$，则存在正整数 $z_1,\ldots,z_b$ 满足

$$
\boxed{\displaystyle
x\equiv\prod_{i=1}^b z_i\pmod{3^s},\qquad
\gcd(z_i,6)=1,\qquad z_i\le 3^{m/2},\qquad
b\le 1+N\tau(N)\le 1+N^2 .}
\tag{2}
$$

给定 $m,N,L,s$ 和 $x$ 的标准整数代表，可用 $(m+N)^{O(1)}$ 位时间和工作位数确定性地构造这些因子。多项式的次数与所有参数无关。可用 $1$ 补足任意指定的更大因子数。若约定允许 $s=0$，模 $1$ 的同余直接取一个因子 $1$ 即可。

## 1. 一组可以独立替换的因子

对 $h\ge1$ 及正整数 $u$，令

$$
T=2\cdot3^h u,\qquad
B_h(u)=T^N-1=\prod_{d\mid N}\Phi_d(T). \tag{3}
$$

$\Phi_d$ 是第 $d$ 个分圆多项式。把 $X^N-1$ 的复根按乘法阶分组即得 (3)，各组的大小为 $\varphi(d)$。按 $d$ 递增，用 $X^d-1$ 除以已经得到的真约数对应的首一多项式之积，整系数长除法给出 $\Phi_d\in\mathbb Z[X]$。参见 [Garrett《Abstract Algebra》第 8 章定理 2.0.2](https://www-users.cse.umn.edu/~garrett/m/algebra/notes_2023-24/08.pdf#page=3)。

式 (3) 中每个因子都为正，因为实根只可能是 $\pm1$，非实根成共轭对，且 $T>1$。因 $6\mid T$，整数 $T^N-1$ 与 $6$ 互素，其每个正因子也与 $6$ 互素。由单位根的模长为 $1$ 和 $\varphi(d)\le F$ 得

$$
1\le \Phi_d(T)\le (T+1)^{\varphi(d)}\le(T+1)^F. \tag{4}
$$

**替换规则。** 设 $w\ge1$。已知模 $3^{Nh+w}$ 的单位 $R$，且 $R\equiv1\bmod 3^{Nh+1}$。可求唯一的 $1\le u<3^w$，$u\equiv1\bmod3$，使得

$$
B_h(u) B_h(1)^{-1}\equiv R\pmod{3^{Nh+w}}. \tag{5}
$$

事实上，$B_h(u)-B_h(1)=2^N3^{Nh}(u^N-1)$。取 $R$ 的任一整数代表，式 (5) 等价于

$$
u^N\equiv C=1+2^{-N} B_h(1)\frac{R-1}{3^{Nh}}
\pmod{3^w}. \tag{6}
$$

这里分式是整数整除，更换代表只使商改变 $3^w$ 的倍数。$2^{-N}$ 是模 $3^w$ 的逆幂。已知 $C\equiv1\bmod3$，从 $u_1=1$ 开始，若已解到模 $3^j$，则

$$
(u_j+c3^j)^N\equiv u_j^N+c3^jNu_j^{N-1}\pmod{3^{j+1}}.
$$

由于 $3\nmid Nu_j^{N-1}$，在 $c=0,1,2$ 中恰有一个使右侧与 $C$ 同余。重复到 $j+1=w$ 即得 (6) 的解。此为 [Hensel 引理的单根情形](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=1)。式 (5) 的逆元只用于计算替换参数，实际输出将整组 $B_h(1)$ 换成整组 $B_h(u)$。

只看这条局部规则，可取 $N=2$、$h=1$、$w=2$ 和 $R=28\bmod81$。基准积 $B_1(1)=35=5\cdot7$，式 (6) 化为 $u^2\equiv7\bmod9$，选择 $u\equiv1\bmod3$ 的解 $4$。替换后 $B_1(4)=575=23\cdot25$，而 $575-28\cdot35=-405$ 刚好是 $81$ 的倍数。这里验证的是单次替换，(1) 只在控制整条乘积的大小和长度时才需要。

## 2. 逐块匹配目标

取

$$
h_0=\left\lfloor\frac{m-4}{2N}\right\rfloor,\qquad
\Delta=\left\lfloor\frac{m}{4NF}\right\rfloor,\qquad
h_j=h_0+j\Delta,\qquad a_j=Nh_j+1.
$$

由 (1) 得 $h_0\ge1$、$a_0\le m/2-1$ 和 $\Delta\ge m/(8NF)\ge1$。令 $J$ 为首个满足 $a_J\ge s$ 的非负下标。每步增加 $N\Delta$ 位，因此

$$
J\le\left\lceil\frac{s}{N\Delta}\right\rceil
\le 8LF\le N. \tag{7}
$$

先为每个 $0\le j<J$ 预留一组 $B_{h_j}(1)$。置 $t_0=\min(a_0,s)$，选择正奇数 $A$ 使

$$
A\equiv x\left(\prod_{j=0}^{J-1}B_{h_j}(1)\right)^{-1}
\pmod{3^{t_0}},\qquad 1\le A<2\cdot3^{t_0}.
$$

取最小正代表，若是偶数就加上奇数 $3^{t_0}$。故 $\gcd(A,6)=1$ 且 $A<3^{m/2}$。$J=0$ 时这一个因子已完成构造。

依次处理 $j=0,\ldots,J-1$。进入第 $j$ 步时的乘积为

$$
P_j=A\prod_{i<j} B_{h_i}(u_i)\prod_{j\le i<J}B_{h_i}(1),
\qquad P_j\equiv x\pmod{3^{a_j}}.
$$

此时 $a_j<s$。令 $t=\min(a_{j+1},s)$、$w=t-Nh_j$，则 $2\le w\le N\Delta+1$。取 $R=xP_j^{-1}\bmod 3^t$。上式保证 $R\equiv1\bmod3^{Nh_j+1}$，可由 (5) 确定 $u_j$。于是

$$
P_{j+1}=P_j\, B_{h_j}(u_j)/B_{h_j}(1)
\equiv x\pmod {3^t}.
$$

此处的分母原本就是 $P_j$ 中预留的一组因子。最后一步得到 $P_J\equiv x\bmod3^s$。

## 3. 因子大小、数目和构造费用

任一使用到的下标 $j<J$ 满足 $Nh_j<a_j<s\le Lm$，且 $u_j<3^w$。由 (1) 和 (4)，

$$
\begin{aligned}
\log_3\Phi_d(2\cdot3^{h_j}u_j)
&\le F(h_j+w+1)\\
&\le F\left(\frac{Lm}{N}+\frac m{4F}+2\right)\\
&\le \frac m8+\frac m4+\frac m{4N}
\le \frac m2.
\end{aligned}
$$

输出 $A$ 以及 (3) 给出的全部 $J\tau(N)$ 个分圆因子。由 (7) 即得 (2)。整数积 $P_J$ 本身可以很大，不要求它等于 $x$ 的标准代表。若需保留进位，可用

$$
\log_3 P_J\le \tfrac12 m(1+N\tau(N))
$$

估计精确整数的位长。

所有 $P_j$ 在计算同余时都可只保留模 $3^s$ 的值。模数位长为 $O(s)=O(Nm)$，每次取逆用扩展欧几里得算法，式 (6) 的逐位提升至多做 $s$ 步，每步只用模乘和模幂。求出 $T$ 后，按约数 $d\mid N$ 递增，直接将整数 $T^d-1$ 除以各真约数 $e\mid d$ 对应的 $\Phi_e(T)$ 的积。由 (3) 这是整除，所有中间整数的位长均为 $O(N(1+\log T))$。用试除枚举 $N$ 的约数，配合朴素位运算即可得到统一的 $(m+N)^{O(1)}$ 上界。

## 4. 固定 $L$，包括 $L=20$

总能找到满足 $8L\varphi(N)\le N$ 的无平方因子偶数 $N$ 且 $3\nmid N$。对 $R\ge3$ 取 $N_R=\prod_{\ell\le R,\ \ell\ne3}\ell$，乘积只遍历素数。展开有限个几何级数给出

$$
\frac{N_R}{\varphi(N_R)}
=\frac23\prod_{\ell\le R}\left(1-\frac1\ell\right)^{-1}
\ \ge\ \frac23\sum_{a=1}^{\lfloor R\rfloor}\frac1a
\ \longrightarrow\ \infty.
$$

故对固定 $L$，可依次加入素数直至满足条件，所得 $N$ 只依赖 $L$。对 $m\ge m_*=8N\varphi(N)$，统一引理即给出常数个不超过 $Y$ 的因子，位时间为 $\operatorname{poly}_L(m)$。

若要求覆盖所有 $m\ge2$，则在 $2\le m<m_*$ 时使用 $5$。它在模 $3^s$ 下的阶为 $2\cdot3^{s-1}$。事实上 $5\equiv-1\bmod3$，$v_3(5^2-1)=1$。若 $v_3(b-1)\ge1$，则 $v_3(b^3-1)=v_3(b-1)+1$，直接展开 $(1+(b-1))^3$ 即得。因此 $v_3(5^{2\cdot3^j}-1)=j+1$，结合 Euler 定理便得所述阶。枚举 $5$ 的连续幂可找到目标，将相应个数的 $5$ 输出，零次幂改用一个 $1$。因 $5\le3^m$，可取统一常数

$$
C(L)=\max\bigl(1+N\tau(N),\ 2\cdot3^{Lm_*}\bigr).
$$

小 $m$ 部分的上界只依赖 $L$。对 $L=20$ 和 $m\to\infty$，确定性位时间 $\operatorname{poly}_{20}(m)=Y^{o(1)}$，工作位数也是 $m$ 的多项式。上面的常数极大，此处只给渐近保证。$m=1$ 时允许的因子只有 $1$，无法表示模 $3$ 的 $2$，因此原断言在这个端点不成立。

## 5. 随输入位长极慢增长的 $L$

设 $n$ 是外部输入位长，$m=\Theta(\sqrt{n\log n})$。令 $U=\lfloor\log_2\log_2 n\rfloor$。在 $2\le N\le U$ 中枚举所有 $3\nmid N$ 的无平方因子偶数，选使 $N/\varphi(N)$ 最大者，平局取最小者。置

$$
L=L(n)=\left\lfloor\frac{N}{8\varphi(N)}\right\rfloor .
$$

第 4 节的每个固定 $N_R$ 最终都会落入枚举范围，故 $L(n)\to\infty$。充分大的 $n$ 保证 $L\ge1$ 且 $8N\varphi(N)\le 8U^2\le m$，从而 (1) 同时成立。$U$ 可用两次整数二进制位长求得，所有候选的检验和比值比较均可在 $U^{O(1)}$ 位时间内用试除与交叉相乘完成，另计读入 $n$ 的时间。此选法使用统一引理，无需存储或枚举随 $L$ 变化的 $C(L)$。

因此每个 $s\le L(n)m$ 的一次构造只需 $n^{O(1)}$ 位时间和空间，且因子数满足

$$
b\le 1+U^2=O((\log\log n)^2)
=o\!\left(\sqrt{n/\log n}\right).
$$

该估计适用于单个单位的一次分解。若要同时处理多个单位，需要另计调用次数。
