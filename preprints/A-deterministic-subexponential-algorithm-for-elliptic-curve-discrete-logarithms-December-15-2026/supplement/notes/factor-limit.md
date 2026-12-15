# 消去低次项需要多少个整系数因子

设 $N,d\ge1$ 为整数，
$$
P(X)=\prod_{\nu=1}^b P_\nu(X)\in\mathbb Z[X],\qquad
P_\nu(0)=1,\quad \deg P_\nu\le d,\quad P\ne1,\quad
P(X)\equiv1\pmod{X^N}.
$$
记 $D=\deg P$，因子按重复次数计。允许不同的二次因子在不同的二次域中分裂，系数大小及符号均不限。对偶数代入值为正奇数的情形，下界仍然适用。甚至无需假设 $[X^N]P\ne0$ 或 $3\nmid N$。

**定理。** 令 $s_c(j)$ 为非负整数 $j$ 的 $c$ 进制数字和，规定 $s_c(0)=0$。

* 当 $d=2$ 时，置 $k=\lfloor N/4\rfloor$，则
$$
2b\ge D\ge
\max\left\{N,\ 2^{\lfloor N/6\rfloor},\ 2^{\,k-s_8(k)}\right\}.
\tag{1}
$$
特别地，$b\ge 2^{N/4-O(\log(N+1))}$。当 $N=4\cdot8^j$ 时，第三项给 $D\ge 2^{N/4-1}$。
* 对任意 $d$，有
$$
db\ge D\ge\max\left\{N,\ 2^{\lfloor N/2^{d+1}\rfloor}\right\}. \tag{2}
$$
因此，对任意固定的次数上界，所需因子总数至少随 $N$ 指数增长。如果 $b$ 至多为 $N$ 的固定次多项式，则必有 $d\ge\log_2 N-\log_2\log_2 N-O(1)$。

第 2 节直接证明 (1) 中的 $2^{\lfloor N/6\rfloor}$，已足以排除二次因子的多项式个数。第 3 节处理一般次数。第 4 节给出二次情形更强的八进制数字和界。

## 1. 从消矩到单位个数的整除性

在 $\overline{\mathbb Q}_2$ 中取全部倒根，按重数写成
$$
P(X)=\prod_{i=1}^{D}(1-\lambda_i X).
$$
这里每个 $\lambda_i$ 都非零。若对应因子的实际次数为 $j$，则 $\lambda_i$ 是首一整系数多项式 $T^j P_\nu(1/T)$ 的根。由形式对数导数
$$
-\frac{XP'(X)}{P(X)}=\sum_{j\ge1}\left(\sum_i\lambda_i^j\right)X^j
$$
得到
$$
\sum_i\lambda_i^j=0\qquad(1\le j<N). \tag{3}
$$
另有 $D\ge N$，因为 $P\ne1$。

固定 $v=v_2$ 在 $\overline{\mathbb Q}_2$ 上的延拓，约定 $v(2)=1$、$v(0)=+\infty$。对每个 $K_i=\mathbb Q_2(\lambda_i)$，记分歧指数和剩余次数为 $e_i,f_i$。局部域的标准结论给出
$$
v(K_i^\times)=e_i^{-1}\mathbb Z,\qquad
\mathcal O_{K_i}/\mathfrak m_{K_i}=\mathbb F_{2^{f_i}},\qquad
e_i f_i=[K_i:\mathbb Q_2]\le d .
\tag{4}
$$
这里 $\mathcal O_{K_i}$ 为 $v\ge0$ 的元素，$\mathfrak m_{K_i}$ 为 $v>0$ 的元素。赋值唯一延拓，故局部共轭元具有相同的赋值。可参见 [Yichao Tian《Lectures on Algebraic Number Theory》定理 8.5.1、§9.1.3 与命题 9.1.4](https://janschuetz.perso.math.cnrs.fr/lehre/ANT.pdf#page=106)。式 (4) 在每个 $K_i$ 内分别使用，所有倒根的合成域可以有远大于 $d$ 的次数。

令
$$
h=\min_i v(\lambda_i)\ge0,\qquad
M=\#\{i:v(\lambda_i)=h\}\ge1.
$$
非负性来自倒根的整性。以下取 $y_i=\alpha\lambda_i^t$，其中 $t$ 是正整数，$v(\alpha)=-th$。这样 $y_i$ 均为整元，其中恰有 $M$ 个单位。由 (3)，只要 $H(0)=0$ 且 $t\deg H<N$，便有
$$
\sum_i H(y_i)=0. \tag{5}
$$

**分离引理。** 设 $A,B$ 为某个有限扩张的赋值环中的首一多项式，模极大理想后互素，$A(0)=0$。设 $t(\deg A+\deg B-1)<N$，且对整数 $u\ge1$ 满足
$$
v(A(y_i))\ge u\quad(v(y_i)>0),\qquad
v(B(y_i))\ge u\quad(v(y_i)=0).
\tag{6}
$$
则 $2^u\mid M$，从而 $D\ge M\ge2^u$。

**证明。** 记 $a=\deg A$、$b'=\deg B$。将映射 $(U,V)\mapsto AU+BV$ 限制到 $\deg U<b'$、$\deg V<a$，目标空间取次数 $<a+b'$ 的多项式。按幂基得到方阵。约化到剩余域后，由互素性及次数界知核为零，所以行列式为单位。故能在赋值环内解出 $AU+BV=1$。取 $H=AU$ 代入 (5)。对非单位 $y_i$ 有 $v(H(y_i))\ge u$，对单位则有 $v(H(y_i)-1)\ge u$。超度量三角不等式给 $v(M)\ge u$。这里 $M$ 是一个正的有理整数，所以结论是普通的整数整除。$\square$

在以下应用中，若拟取的 $u=0$，直接使用 $M\ge1$。

## 2. 任意二次因子的简短证明

令 $d=2$，取 $u=\lfloor N/6\rfloor$。由 (4)，$h$ 是整数或半奇整数。局部一次扩张有 $(e,f)=(1,1)$，不分歧二次扩张有 $(e,f)=(1,2)$，分歧二次扩张有 $(e,f)=(2,1)$。在后一种扩张中，模极大理想取值为零只保证赋值至少 $1/2$。

**若 $h$ 为整数**，取 $y_i=2^{-h}\lambda_i$，$t=1$。非单位的赋值至少为 $1/2$。单位的剩余若为 $1$，则 $v(y_i-1)\ge1/2$。若为 $\mathbb F_4\setminus\mathbb F_2$ 中的元素，则必有 $e_i=1$，且 $v(y_i^2+y_i+1)\ge1$。所以取
$$
A(T)=T^{2u},\qquad
B(T)=\big((T-1)^2(T^2+T+1)\big)^u
$$
满足 (6)。模二后两者互素，次数和 $6u$。

**若 $h$ 为半奇整数**，取 $y_i=2^{-2h}\lambda_i^2$，$t=2$。非单位满足 $v(y_i)=2(v(\lambda_i)-h)\ge1$。对单位而言，$v(\lambda_i)=h$ 迫使 $e_i=2$，故剩余域为 $\mathbb F_2$，$v(y_i-1)\ge1/2$。取
$$
A(T)=T^u,\qquad B(T)=(T-1)^{2u}.
$$
这时 $t(\deg A+\deg B-1)=2(3u-1)<N$。两种情形均得到 $2^u\mid M$。

## 3. 推广到可变的次数上界

写 $h=a/t$ 为最简分数，$a\ge0$、$t\ge1$，其中 $h=0$ 时取 $t=1$。由 (4) 有 $t\le d$。取 $y_i=2^{-a}\lambda_i^t$。单位 $y_i$ 对应 $t\mid e_i$。置
$$
c=\lfloor d/t\rfloor,\qquad
F(T)=\prod_{j=1}^{c}(T^{2^j-1}-1)^t.
$$
若 $y_i$ 是单位，凡 $f_i\mid j$ 就有 $v(y_i^{2^j-1}-1)\ge1/e_i$。于是
$$
v(F(y_i))\ge\frac{t}{e_i}\left\lfloor\frac{d}{tf_i}\right\rfloor\ge1,
$$
因为 $e_i/t$ 是整数且 $e_if_i\le d$。若 $y_i$ 为非单位，则 $v(y_i)\ge1/d$。在特例 $(d,t)=(3,3)$ 中还可以用 $v(y_i)\ge1/2$，因为 $3v(\lambda_i)-a$ 的分母至多为二。

取 $w=d$，但在 $(d,t)=(3,3)$ 时取 $w=2$。用 $A(T)=T^{wu}$、$B(T)=F(T)^u$ 即可满足 (6)，且 $F(0)=\pm1$。定义
$$
C=t\big(w+t(2^{c+1}-c-2)\big).
$$
因为 $\deg F=t(2^{c+1}-c-2)$，可取 $u=\lfloor N/C\rfloor$。核对 $C\le2^{d+1}$ 如下。

* 若 $c\ge2$，由 $d<t(c+1)$ 得 $C<t^2\,2^{c+1}$。又 $t\le2^{t-1}$，故 $t^2\le 2^{c(t-1)}$ 且 $ct\le d$。
* 若 $c=1$，则 $C=t(w+t)\le2d^2$。对 $d=1,2$ 和 $d\ge4$，$2d^2\le2^{d+1}$。余下 $d=3$ 时，$t=2,3$ 分别给出 $C=10,15$，均不超过 $16$。

这就证明了 (2)。若 $b=N^{O(1)}$，当 $d\le N$ 时取对数可得 $N/2^{d+1}=O(\log N)$，即所述 $d$ 的必要下界。当 $d>N$ 时该下界自然满足。

## 4. 二次情形的加强

本节构造更低次数的分离多项式。先处理所有二次扩张中赋值恰为 $1/2$ 的元素，以及剩余不属于 $\mathbb F_2$ 的单位。然后在赋值至少为 $1$ 的区域递归。

### 4.1 两类局部二次多项式

把非负整数 $j$ 的二进制位按从低到高的次序记为 $b_0,b_1,\ldots$。令
$$
\alpha_j=\sum_{i\ge0}b_{2i}2^i,\qquad
\beta_j=\sum_{i\ge0}b_{2i+1}2^i.
$$
规定 $\alpha_j$ 的最低 $\lceil l/2\rceil$ 位和 $\beta_j$ 的最低 $\lfloor l/2\rfloor$ 位，就等价于规定 $j$ 模 $2^l$ 的一个类。在 $0\le j<m$ 中这个类至少出现 $\lfloor m/2^l\rfloor$ 次。

对 $m\ge0$，定义首一整系数多项式
$$
\begin{aligned}
E_m(T)&=\prod_{j=0}^{m-1}
  (T^2+2\alpha_jT+2+4\beta_j),\\
U_m(T)&=\prod_{j=0}^{m-1}
  (T^2+(1+2\alpha_j)T+1+2\beta_j).
\end{aligned} \tag{7}
$$
空积取一。对任意在 $\mathbb Q_2$ 上次数至多二的整元 $z$，有
$$
\begin{aligned}
v(E_m(z))&\ge 2m-\tfrac12s_2(m) && (v(z)=1/2),\\
v(E_m(z))&=m && (v(z)\ge1),\\
v(U_m(z))&\ge \tfrac43m-\tfrac13s_4(m)
   && (\bar z\in\mathbb F_4\setminus\mathbb F_2).
\end{aligned} \tag{8}
$$

第一行中，$z$ 的局部最小多项式必为 $T^2+2\alpha T+2+4\beta$，$\alpha,\beta\in\mathbb Z_2$。这是因为两个共轭根的赋值均为 $1/2$，故常数项的赋值恰为一，而一次项的赋值至少为 $1/2$ 且为整数或无穷大。式 (7) 中第 $j$ 个因子在 $z$ 的值为
$$
2(\alpha_j-\alpha)z+4(\beta_j-\beta).
$$
其赋值至少为 $3/2$。若交替排列的前 $l$ 位与 $\alpha,\beta$ 一致，则至少为 $3/2+l/2$。对每个 $l\ge1$ 分别累加这半个单位的增益，得到下界
$$
\frac{3m}{2}+\frac12\sum_{l\ge1}\left\lfloor\frac{m}{2^l}\right\rfloor
=2m-\frac12s_2(m).
$$
第二行中每个因子的常数项赋值为一，其他项赋值至少为二。

第三行中，最小多项式模二必为 $T^2+T+1$，因此可写为 $T^2+(1+2\alpha)T+1+2\beta$。若 $\alpha_j,\beta_j$ 同时在模 $2^l$ 下与 $\alpha,\beta$ 匹配，该因子赋值至少为 $1+l$。这给出下界 $m+\sum_{l\ge1}\lfloor m/4^l\rfloor$。上述等式均使用了直接按进制展开即可验证的恒等式
$$
\sum_{l\ge1}\lfloor m/c^l\rfloor=(m-s_c(m))/(c-1).
$$

### 4.2 覆盖所有二次整元

置 $Q_0=1$。对 $k\ge1$ 写 $k=8r+j$，其中 $0\le j<8$。定义
$$
\begin{aligned}
G_k(T)&=E_{3r}(T)\,2^{4r}Q_r(T/2),\\
A_k(T)&=T^{4j}G_k(T),\\
B_k(T)&=G_k(T-1)U_{6r}(T),\\
Q_k(T)&=A_k(T)B_k(T).
\end{aligned} \tag{9}
$$
归纳可知 $\deg Q_r=4r$，故 $2^{4r}Q_r(T/2)$ 为整系数首一多项式，模二为 $T^{4r}$。于是 $\deg G_k=10r$，$\deg Q_k=32r+4j=4k$。模二后
$$
A_k(T)\equiv T^{10r+4j},\qquad
B_k(T)\equiv(T-1)^{10r}(T^2+T+1)^{6r}.
$$
特别地，$A_k(0)=0$ 且二者模二互素。

记 $u_k=k-s_8(k)$。对任意次数至多二的局部整元 $z$，证明
$$
\begin{cases}
v(A_k(z))\ge u_k,&v(z)>0,\\
v(B_k(z))\ge u_k,&v(z)=0 .
\end{cases} \tag{10}
$$
两者都推出 $v(Q_k(z))\ge u_k$。当 $k<8$ 时 $u_k=0$，包括递归初始的 $Q_0$。若 $k\ge8$，则 $u_k=8r-s_8(r)$，依次考虑下列情形。

1. 若 $v(z)\ge1$，则 $z/2$ 仍为整元。由 (8) 与归纳假设，
   $v(G_k(z))\ge3r+4r+u_r=8r-s_8(r)$。
2. 若 $v(z)=1/2$，则 $v(z/2)=-1/2$。在 $Q_r(z/2)$ 中，首项赋值为 $-2r$，其余项赋值更大。故
   $v(G_k(z))\ge6r-\tfrac12 s_2(3r)+2r$。
   由进位只会减少数字和，
   $s_2(3r)\le2s_2(r)\le2s_8(r)$。
3. 若 $\bar z=1$，则前两种情形可应用于 $z-1$，给出 $G_k(z-1)$ 的所需界。
4. 若 $\bar z\in\mathbb F_4\setminus\mathbb F_2$，则由 (8) 得
   $v(U_{6r}(z))\ge8r-s_4(6r)/3$。
   对每个 $i\ge0$，$s_4(6\cdot8^i)=3$，因为 $6=(12)_4$、$48=(300)_4$，而乘 $64$ 只在四进制末尾添零。将 $r$ 按八进制展开，得 $s_4(6r)\le3s_8(r)$。

这证明了 (10)。若 $h$ 为整数，令 $y_i=2^{-h}\lambda_i$，取 $k=\lfloor N/4\rfloor$。当 $u_k>0$ 时，直接用 $A_k,B_k$ 和分离引理即得 $2^{u_k}\mid M$。

### 4.3 最小赋值为半奇整数

写 $h=a+1/2$，选 $\pi^2=2$，取 $y_i=\lambda_i/(2^a\pi)$。此时 $y_i$ 的局部次数可能超过二，但 $z_i=\pi y_i=2^{-a}\lambda_i$ 的局部次数仍至多为二。对 $v(y_i)>0$ 有 $v(y_i)\ge1/2$，对 $v(y_i)=0$ 有 $v(z_i)=1/2$。本段在 $\mathbb Q_2(\pi)$ 的赋值环上取
$$
A(T)=T^{2k},\qquad B(T)=2^{-k} E_k(\pi T)
=\prod_{j=0}^{k-1}\big(T^2+\pi\alpha_jT+1+2\beta_j\big).
$$
两者均为首一整元多项式，模极大理想后为 $T^{2k}$ 和 $(T-1)^{2k}$，次数和为 $4k$。非单位有 $v(A(y_i))\ge k$。对单位使用 (8) 得
$$
v(B(y_i))\ge k-\tfrac12s_2(k)\ge k-s_8(k).
$$
这里 $y_i$ 是 $\lambda_i$ 的固定倍数，式 (5) 中取 $t=1$。因此 (1) 在这个分支也成立。

## 5. 小参数核对与适用范围

* 当 $N=1$ 时，(3) 没有约束，$P=1+X$ 达到 $D=1$。当 $N=2$ 时，$P=1+X^2$ 给 $D=2$。当 $d=1$ 且 $N\ge3$ 时，所有倒根都是非零整数，其平方和不可能为零。
* $P=(1+X)(1-X+X^2)=1+X^3$ 的三个倒根都是单位，其中两个在不分歧二次扩张中。$M=3$，说明不能假设 $M$ 总是偶数。$P=(1+2X+2X^2)(1-2X+2X^2)=1+4X^4$ 的四个倒根均为 $\pm1\pm\mathrm i$，平方为 $\pm2\mathrm i$，故 $h=1/2$。这两个例子分别检验了两类剩余域及半奇赋值的可能性。
* $1\le k<8$ 时 $u_k=0$，不需要用常数多项式分离。$k=8$ 时 (9) 中 $G_8=E_3\,2^4Q_1(T/2)=E_3 T^4$，在 $v(z)=1/2$ 处给出 $5+2=7$，在 $v(z)\ge1$ 处给出 $3+4=7$。$U_6$ 在非二元剩余处也至少给出 $6+\lfloor6/4\rfloor=7$。当 $N=32$ 时 $2^7\mid M$，而用于分离的多项式次数至多 $31$，没有使用第 $32$ 个幂和。

另作有限算术核对。对 $1\le m\le64$、$0\le\alpha,\beta<16$ 的 $16\,384$ 组参数，逐项求和
$$
\begin{aligned}
&\sum_{j<m}\min\left(\tfrac32+v(\alpha_j-\alpha),\ 2+v(\beta_j-\beta)\right),\\
&\sum_{j<m}\left(1+\min\left(v(\alpha_j-\alpha),v(\beta_j-\beta)\right)\right).
\end{aligned}
$$
第一式中两项的有限赋值相差半整数，第二式中 $1,\bar z$ 在 $\mathbb F_2$ 上线性无关，故它们分别给出 (8) 第一行和第三行的实际赋值。每个 $m$ 上两式各自的最小值均达到 (8) 的下界。还对 $1\le t\le d\le64$ 核对了 $C\le2^{d+1}$，对 $1\le k\le65\,536$ 核对了 (10) 归纳所用的数字和不等式。以上核对仅覆盖所列有限范围。

[高斯整数消矩笔记第 7 节](harmonic-products.md) 对全部取自 $\mathbb Z[\mathrm i]$ 的非平凡多重集 $\mathcal Z$，在复幂和消失的条件下得到更强的 $|\mathcal Z|\ge5^{(N-1)/4}$。若只知道各复幂和的实部消失，需与共轭多重集合并，得到 $|\mathcal Z|\ge5^{(N-1)/4}/2$。这里的 (1) 允许不同的整系数二次因子同时出现，代价是底数较小。与该笔记的指数上界合用，说明在要求精确消去 $X,\ldots,X^{N-1}$ 时，即使允许任意整系数二次因子，总因子数的最优量级仍为 $\exp(\Theta(N))$。

这个下界按展开后的重数计算。它不限制用二进制记录重复因子的描述长度。对[三进制单位分块](blocks.md)而言，它只约束经由上述整多项式精确消矩的构造。仅要求模 $3^s$ 的乘积同余时，不能据此断言因子数下界，也不能由此推出一般离散对数算法的时间下界。
