# 椭圆网倍乘商在零点处的取值与高度

本节处理正整数 $b$，包括 $b$ 为偶数和域的特征整除 $b$ 的情形。记 $W_v=W(v)$。当 $\sum_i[v_i]P_i=O$ 时，应当区分两个量。未归一化的商 $C_{b,v}$ 随所用的网变化。完全周期化后的商 $K_b$ 在 $O$ 处恒取 $b$ 在基域中的像。

## 1. 从除法多项式得到处处有定义的商

取光滑长 Weierstrass 曲线

$$
y^2+(a_1x+a_3)y=x^3+a_2x^2+a_4x+a_6.
$$

设有 $d\ge 1$ 个仿射点 $P_i=(x_i,y_i)$，各 $x_i$ 互异且 $Z_i=2y_i+a_1x_i+a_3\ne 0$。取 $W_{e_i}=W_{e_i+e_j}=1$（$i\ne j$），$W_{2e_i}=Z_i$。符号约定及复合公式见 [Stange，命题 3.8、引理 4.2、命题 4.3、定理 4.4](https://arxiv.org/pdf/0710.1316)。[网的同时提升](net-lift.md) 第 2 节也给出了这一约定下的行列式。如果所取点各自的阶都大于三，网的非退化条件自动满足。

写

$$
\begin{aligned}
b_2&=a_1^2+4a_2, & b_4&=a_1a_3+2a_4, & b_6&=a_3^2+4a_6,\\
b_8&=a_1^2a_6+4a_2a_6-a_1a_3a_4+a_2a_3^2-a_4^2,\\
Z&=2y+a_1x+a_3, & F(x)&=Z^2=4x^3+b_2x^2+2b_4x+b_6.
\end{aligned}
$$

令 $\epsilon_b$ 在 $b$ 为偶数时取 $1$，否则取 $0$。第 $b$ 个除法多项式写成 $\psi_b=Z^{\epsilon_b}P_b(x)$，其中 $P_b(x)$ 为整系数通用多项式。这里带下标的多项式 $P_b(x)$ 与点 $P_i$ 用自变量区分。初值为

$$
\begin{aligned}
P_1(x)&=P_2(x)=1,\\
P_3(x)&=3x^4+b_2x^3+3b_4x^2+3b_6x+b_8,\\
P_4(x)&=2x^6+b_2x^5+5b_4x^4+10b_6x^3+10b_8x^2\\
&\qquad +(b_2b_8-b_4b_6)x+b_4b_8-b_6^2.
\end{aligned}
$$

将 Ward 恒等式应用于 $(j+1,j)$ 和 $(j+1,j-1)$，再收集 $Z$ 的幂，得到无除法递推

$$
\begin{aligned}
P_{2j+1}&=F^{2\epsilon_j}P_{j+2}P_j^3
             -F^{2(1-\epsilon_j)}P_{j-1}P_{j+1}^3 && (j\ge2),\\
P_{2j}&=P_j(P_{j+2}P_{j-1}^2-P_{j-2}P_{j+1}^2) && (j\ge3).
\end{aligned}
\tag{1}
$$

给 $x$ 权 $2$、$a_i$ 权 $i$。由 (1) 得 $P_b$ 加权齐次，权为 $2L_b=b^2-1-3\epsilon_b$。写 $P_b=\sum_{j=0}^{L_b}c_{b,j}x^j$。最高次系数

$$
c_{b,L_b}=b/2^{\epsilon_b}\in\mathbb Z
\tag{2}
$$

可从初值和 (1) 归纳得到。奇数下标的最高次系数是 $(j+2)j^3-(j-1)(j+1)^3=2j+1$。偶数下标的最高次系数是 $j((j+2)(j-1)^2-(j-2)(j+1)^2)/4=j$。这里先在整数中计算，再专门化到任意特征，仍按形式上界 $L_b$ 保留全部系数。

置 $R_v=\sum_i[v_i]P_i$，并定义

$$
s_v=W_v,\qquad X_v=x_1W_v^2-W_{v+e_1}W_{v-e_1}.
\tag{3}
$$

当 $R_v\ne O$ 时，加法公式给出 $X_v=s_v^2 x(R_v)$。式 (3) 在 $R_v=O$ 时依然有定义。对偶数 $b$，还需要一个三次式。取 $a=e_1$，$c=e_2$，若 $d=1$ 则改取 $a=c=e_1$。令

$$
T_v=
-\frac{
 W_{v+a}W_{v-a-c}W_{v+c}
 +W_{v+a+c}W_{a-v}W_{v-c}
}{W_a W_{a+c} W_c}.
\tag{4}
$$

分母在 $d\ge2$ 时为 $1$，在 $d=1$ 时为 $Z_1$。将 $(p,q,r,s)=(v,v-c,a,c)$ 代入 [椭圆网递推式](https://arxiv.org/pdf/0710.1316#page=4) 得 $W_{2v}=W_v T_v$。在 $R_v\ne O$ 时，复合公式给出 $T_v=s_v^3 Z(R_v)$。

**引理 1。** 以下表达式在全部允许的专门化上有定义，且满足 $W_{bv}=W_v C_{b,v}$。

$$
\boxed{\displaystyle
C_{b,v}=T_v^{\epsilon_b}
 \sum_{j=0}^{L_b} c_{b,j} X_v^j s_v^{2(L_b-j)}.}
\tag{5}
$$

对奇数 $b$，直接省去 $T_v$。对 $v=0$，有 $C_{b,0}=b$。

**证明。** 对 $v\ne0$，先在特征零的通用函数域中工作。此时 $R_v$ 为非零点，且 $W_{bv}=\psi_b(R_v) W_v^{b^2}$。代入 (3)、(4) 即得 (5) 和乘法恒等式。所有式子都在只逆转坐标差与 $Z_i$ 的通用坐标环中有意义。曲线方程对每个 $y_i$ 首一，未局部化的坐标环在 $\mathbb Z[a_1,a_2,a_3,a_4,a_6,x_1,\dots,x_d]$ 上自由。该环无整数挠元，局部化保持此性质。因此乘法恒等式可约化到任意特征，包括 $p\mid b$。若 $v=0$，由奇性得 $(s_0,X_0,T_0)=(0,1,2)$。由 (2) 和 (5) 得所述结果。$\square$

式 (5) 仅用于证明商的正则性与次数界。若一项中出现许多倍乘商，逐个展开 (5) 后做笛卡尔积会增加求和成本。复杂度证明需要另外控制这些商的联合求和。

## 2. 完全周期化及命中零点时的常数

设 $G\subseteq E(\mathbb F_q)$ 为素数阶 $r>3$ 子群，$(r,q-1)=1$，$P_i\in G$。用 $\phi(O)=0$，对 $A\in G\setminus\{O\}$ 取

$$
\phi(A)=\left(\frac{\psi_{\ell}(A)}{\psi_{\ell+r}(A)}\right)^{1/r^2},
\qquad \ell=q-1 .
\tag{6}
$$

根在 $\mathbb F_q^\times$ 中唯一，因两个下标均不被 $r$ 整除，分子、分母均非零。当 $q=2$ 时乘法群只有一个元素。定义

$$
J(v)=\prod_i \phi(P_i)^{\,2v_i^2-v_i\sum_j v_j}
      \prod_{i<j}\phi(P_i+P_j)^{v_i v_j}.
\tag{7}
$$

此式为处处非零的乘法型齐次二次式。由 [Lauter 与 Stange，定理 6 的多点恒等式](https://arxiv.org/pdf/0803.0728#page=5) 得

$$
\phi(R_v)=J(v)W_v .
\tag{8}
$$

为避免单点公式的排印歧义，给出推导。若 $R_v\ne O$，则对 $h=\ell,\ell+r$，依次作两种复合，

$$
\psi_h(R_v)W_v^{h^2}
= W_{hv}
= W_{[h]\mathbf P}(v)
 \prod_i\psi_h(P_i)^{2v_i^2-v_i\sum_j v_j}
 \prod_{i<j}\psi_h(P_i+P_j)^{v_i v_j}.
$$

这里 $W_{[h]\mathbf P}$ 表示把每个基点换成 $[h]P_i$ 的网。两次使用的基点组相同，且 $h$ 在 $G$ 上可逆。两式相除，利用 $(\ell+r)^2-\ell^2\equiv r^2\bmod(q-1)$，再取 $r^2$ 次根即得 (8)。当 $R_v=O$ 时两边均为零。特别地，$\phi([j]A)=\phi(A)^{j^2}\psi_j(A)$。所引文献第 5 页单点公式 (4) 若将指数读作 $j^2-1$，在 $j=1$ 时即与 (6) 不相容。

**引理 2。** 定义 $K_b(A)=\phi([b]A)/\phi(A)$ 对 $A\ne O$，并设 $K_b(O)=b$。对一切 $v$，

$$
\boxed{\displaystyle K_b(R_v)=J(v)^{b^2-1} C_{b,v}.}
\tag{9}
$$

**证明。** 在 $R_v\ne O$ 处由 (8) 及 $J(bv)=J(v)^{b^2}$ 直接得出。现在设 $R_v=O$。记 $M_w=J(w)W_w=\phi(R_w)$。由 $J(v+e_1)J(v-e_1)=J(v)^2J(e_1)^2$ 及 $\phi(-P_1)=-\phi(P_1)$ 得

$$
J(v)^2 X_v=-\frac{M_{v+e_1} M_{v-e_1}}{J(e_1)^2}=1.
$$

式 (4) 的两个三项积中，$J$ 的乘积均为 $J(v)^3 J(a)J(a+c)J(c)$。这是因为三个自变量的平移量在统一符号后之和为零。因而把 (4) 所有 $W$ 换成 $M$，所得值是 $J(v)^3 T_v$。利用 $R_v=O$ 和奇性，两个分子三项积各为 $-M_a M_{a+c} M_c$，故 $J(v)^3 T_v=2$。最后在 (5) 中只有 $j=L_b$ 的项可能非零。由 (2) 得 $J(v)^{b^2-1} C_{b,v}=2^{\epsilon_b} c_{b,L_b}=b$。$\square$

这也说明了未经周期化的商在一般关系 $R_v=O$ 上的值为 $b J(v)^{1-b^2}$。单凭 $W_{bv}=W_v C_{b,v}$ 无法推断该值。

## 3. 显式分母、次数和高度

使用 [网的同时提升](net-lift.md) 第 3 节的记号。简述如下。$a_j,x_i$ 被提升为 $\mathbb Z[T]$ 中次数小于 $m$ 的整系数多项式。记 $L_i=a_1x_i+a_3$，$M_i=x_i^3+a_2x_i^2+a_4x_i+a_6$，

$$
\begin{aligned}
\mathcal R&=\mathbb Z[T,Y_1,\ldots,Y_d]/(Y_i^2+L_iY_i-M_i)_{1\le i\le d},\\
Z_i&=2Y_i+L_i,\qquad C_i=Z_i^2=L_i^2+4M_i,\qquad
D=\prod_i C_i\prod_{i<j}(x_j-x_i).
\end{aligned}
$$

用 $Y_S=\prod_{i\in S}Y_i$ 表示自由基。设 $A\ge8$ 且各输入系数多项式的绝对系数和至多 $A$。对 $U=\sum_S U_S(T)Y_S$ 取

$$
\|U\|=\sum_S \|U_S\|_1 A^{4|S|},\qquad
\delta(U)=\max_{U_S\ne0}(\deg_T U_S+2m |S|).
$$

这两个量分别次乘和次可加，即 $\|UV\|\le\|U\|\|V\|$ 且 $\delta(UV)\le\delta(U)+\delta(V)$。下述估计也适用于保留 $a_j,x_i$ 为独立不定元的通用环。此时以多变量总次数代替 $\deg_T$，取 $m=1$，各输入次数按至多 $1$ 计。

**引理 3。** 若 $\|v\|_1\le H$，$H\ge 1$，设 $L=(H+2)^2$，则

$$
\mathcal C_{b,v}=D^{Lb^2} C_{b,v}\in\mathcal R,\qquad
\|\mathcal C_{b,v}\|\le A^{128d^2Lb^2},\qquad
\delta(\mathcal C_{b,v})\le40d^2Lmb^2 .
\tag{10}
$$

**证明。** 由合流行列式的估计，对 (3)、(4) 中出现的每个 $w$，$\|w\|_1\le H+2$，且

$$
D^L W_w\in\mathcal R,\qquad \|D^L W_w\|\le A^{40d^2L},\qquad
\delta(D^L W_w)\le24d^2Lm.
$$

此外 $\|D\|\le A^{5d^2}$，$\delta(D)\le4d^2m$，而 $D/Z_1$ 因为把因子 $C_1$ 替换成 $Z_1$，也满足这两个上界。直接乘法给出

$$
\begin{array}{c|c|c}
\text{环中元素} & \log_A\|\cdot\|\text{ 的上界} & \delta\text{ 的上界}\\
\hline
D^L s_v&40d^2L&24d^2Lm\\
D^{2L}X_v&82d^2L&49d^2Lm\\
D^{3L+1}T_v&126d^2L&76d^2Lm.
\end{array}
$$

现取 $x$ 为独立变量，$\|P_b\|_*=\sum_j\|c_{b,j}\|_1$。初值给出 $\|F\|_*\le A^4$ 和 $\max_{1\le j\le4}\|P_j\|_*\le A^8$。令 $h(u)=\log_A \max(1,\max_{1\le j\le u}\|P_j\|_*)$，(1) 给出

$$
h(u)\le4h(\lfloor u/2\rfloor+2)+9\qquad (u\ge5).
$$

对 $h+3$ 迭代，利用 $\lfloor u/2\rfloor+2-4=\lfloor(u-4)/2\rfloor$，至多 $\lceil\log_2 u\rceil$ 步到达 $4$。于是 $h(b)\le44b^2$。加权齐次性还给出 $\deg_T c_{b,j}\le m(b^2-1)$。

在 (5) 的每一项使用上表，清分母总指数为 $(b^2-1)L+\epsilon_b$。再乘 $D^{L-\epsilon_b}$ 即得 $\mathcal C_{b,v}$。三行的单位权范数指数分别至多 $40,41,42$ 倍的 $d^2L$，单位权次数至多 $26d^2Lm$。计入 $\|P_b\|_*$、$\deg_T c_{b,j}$ 及补乘的 $D$，得到 (10)。$\square$

若一个乘积有 $u$ 个倍乘商且 $b_i\le B$，可统一乘 $D^{uLB^2}$，次数和对数高度只需把 (10) 中的 $b^2$ 换成 $u B^2$，再将两项常数分别增大 $5$ 与 $4$ 便足够。对多个这样的乘积求和时，系数位长另加项数的二进制对数及常数。所有上界按 $H,B$ 的数值计费。

## 4. 仅用三个初值的替代证明

如果只需要倍乘商的正则性、零点值和多项式量级的系数界，还可完全省去一般的 $P_b(x)$。取

$$
\begin{aligned}
C_{1,v}&=1,\qquad C_{2,v}=T_v,\\
C_{3,v}&=3X_v^4+b_2 X_v^3s_v^2+3b_4 X_v^2s_v^4+3b_6X_vs_v^6+b_8s_v^8.
\end{aligned}
$$

对 $j\ge2$ 递推

$$
\begin{aligned}
C_{2j,v}&=C_{2,jv}C_{j,v},\\
C_{2j+1,v}&=C_{j+2,v}C_{j,v}^3-C_{j-1,v}C_{j+1,v}^3 .
\end{aligned}
\tag{11}
$$

偶数式是两个商相乘。奇数式来自一元子网 $n\mapsto W_{nv}$ 的 Ward 恒等式，在通用函数域中约去 $W_v^4$。分母只由初值引入。对 $v=0$ 直接用初值与递推。令 $w(b)=b^2-1$，则

$$
\begin{aligned}
w(2j)&=3j^2+w(j),\\
w(2j+1)&=w(j+2)+3w(j)=w(j-1)+3w(j+1).
\end{aligned}
$$

因此 $J(v)^{w(b)} C_{b,v}$ 满足相同的 (11)。在 $R_v=O$ 时三个归一化初值依次为 $1,2,3$。由 $(j+2)j^3-(j-1)(j+1)^3=2j+1$ 归纳得到所有归一化值为 $b$。这里的 $jv$ 也对应零点。

再看大小。记 $L=(H+2)^2$。对 $b\ge2$ 可归纳证 $D^{2Lw(b)}C_{b,v}\in\mathcal R$，其范数的 $\log_A$ 至多 $128d^2 L w(b)-1$，加权次数至多 $64d^2 L m w(b)$。初值 $b=2,3$ 由第 3 节表格直接代入，$b=1$ 时单独取常数 $1$。在偶数式中，$C_{2,jv}$ 可使用 $H'=jH$，并将允许的 $L'$ 直接取为 $j^2L\ge(jH+2)^2$，初值估计保持成立。在奇数式中，两个乘积使用的分母总指数相同，每个乘积至少含三个下标大于 $1$ 的因子，范数中的余量足以抵消相加的因子 $2$。这给出不依赖高次除法多项式系数估计的第二种证明。
