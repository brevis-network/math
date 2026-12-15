# 两张 Frobenius 图上的插值与小特征超奇异曲线

**研究结论，待独立复核。** 设 $p$ 为任意素数，$m\ge1$，$F=\mathbb F_{p^m}$ 用不可约多项式及幂基给出。本稿提出以下两个经典确定性最坏位时间上界，均为 $(p+m)^{O(1)}$。这里 $p$ 按数值计入，隐常数与 $p,m$ 无关。

- **乘法群。** 给定 $g,h\in F^\times$，求 $\operatorname{ord}g$ 和使 $g^i=h$ 的最小非负整数 $i$，若无解则报告无解。
- **超奇异椭圆曲线。** 给定任意超奇异长 Weierstrass 曲线 $E/F$ 及 $P,Q\in E(F)$，求 $[i]P=Q$ 的最小非负整数 $i$，或报告无解。此项使用[扩域生成集证明](transfer.md)第 1 至 6 节，特别是带标记同源商的生成性。本文不使用输入点阶、群阶分解或子群成员承诺。

时间包括预处理，工作位也在同一上界内。两项均未使用 GRH。写 $n=3+\lceil\log_2 |F|\rceil$。当 $\log p=O(n^{1/3}(\log n)^{2/3})$ 时，这达到第二阶段 $L_{|F|}[1/3,O(1)]$。当 $p\le n^{O(1)}$ 时，得到输入位长的多项式上界。**对大素域和一般普通曲线，这些结论没有给出第二阶段算法。**

**方法来源。** 沿用用户提供的二元域研究稿《Discrete logarithms in binary fields by interpolation and elliptic curves》中的两轮公共幂插值、四次曲线关联矩阵、模平方比较和比例消去。相应源文件为 interpolation、parameters、circles、secants、solution。下文给出所用链条的推导。改动主要有三处。首先用阿贝尔曲面上的两张图替换二元迹展开。其次选取扭曲点群的奇数阶部分，在奇特征用次数四的同源覆盖。最后用统一的特征多项式比较射影变换，另外处理奇特征中的 Hermitian 代表。本稿不把二元稿的 Lean 结果外推到奇特征。

## 1. 同时延拓两张图上的函数

设 $s$ 为 $p$ 的正整数次幂，$q=s^2$，$k=\mathbb F_q$。这里 $q$ 是辅助域的大小。对 $k$ 上的椭圆曲线 $C$，记 $C'$ 为系数取 $s$ 次幂所得的曲线。记坐标取 $s$ 次幂给出的两个相对 Frobenius 为
$$
 \sigma:C\longrightarrow C',\qquad \tau:C'\longrightarrow C.
$$
取定义在 $k$ 上的有效除子 $D$，记 $a=\deg D$，$D'$ 为相应的共轭除子。

**图延拓引理。** 假设
$$
 a<s,\qquad \#C(k)-2(s+1)a+a^2>0 .
 \tag{1}
$$
在代数闭包上考虑
$$
 W\in L_C((s+1)D),\qquad G\in L_{C'}((s+1)D').
$$
这里 $L_C(H)$ 表示极除子受 $H$ 控制的函数空间，包含零。若 $W(R)=G(\sigma R)$ 对 $R\in C(k)$ 在 $D$ 支撑外均成立，且在支撑内所有有理点处两边作为上述线丛截面均为零，则对 $D$ 支撑以外每个几何点 $V$ 有
$$
 W\ne0\quad\Longrightarrow\quad
 [\operatorname{ord}_V W]_s\le a .
 \tag{2}
$$
其中 $[j]_b$ 表示模 $b$ 的最小非负代表。对 $G$ 同样成立。

**证明。** 在 $Y=C\times C'$ 中令 $\Gamma_1,\Gamma_2$ 分别由 $(R,\sigma R)$ 和 $(\tau S,S)$ 参数化。它们的交点对应 $q$ 次 Frobenius 的不动点，恰为 $C(k)$。两个相对 Frobenius 的微分为零，故两张图的切线分别沿两个坐标轴，交点均横截。每张图都是阿贝尔曲面中的椭圆子群，自交为零，可以用与其不交的平移来算。

记 $\mathcal L=\mathcal O_C(D)\boxtimes\mathcal O_{C'}(D')$，其在两图上的限制分别为题设两条线丛，因为 $\sigma^*D'=sD$ 和 $\tau^*D=sD'$。令
$$
 \mathcal M=\mathcal L(-\Gamma_1-\Gamma_2).
$$
由阿贝尔曲面的 Riemann–Roch 公式和上述交数，
$$
 \chi(Y,\mathcal M)=\tfrac12 c_1(\mathcal M)^2
   =a^2-2(s+1)a+\#C(k)>0 .
$$
由 [Milne《Abelian Varieties》第一章定理 11.1](https://jmilne.org/math/CourseNotes/AV.pdf#page=60)，$\mathcal M$ 诱导的同态到对偶阿贝尔簇的次数为 $\chi^2$，故核有限。指标定理断言其上同调仅有一个次数非零。若该次数为一，Euler 示性数就为负，因此 $H^1(Y,\mathcal M)=0$。这里不需要猜测非零群在零次还是二次。

题设给出的两个截面在交点处相容，故在两图之并上拼成截面。限制正合列和刚得到的消失性说明，该截面可以延拓到 $Y$。取 $L_C(D)$ 的一组基 $f_i$，乘积线丛的全局截面按第一因子展开，再限制到 $\Gamma_1$，得到
$$
 W(R)=\sum_i f_i(R)g_i(\sigma R),\qquad g_i\in L_{C'}(D').
 \tag{3}
$$
在 $V$ 处取局部参数 $t$。每个 $g_i\circ\sigma$ 的局部展开只含 $t^s$ 的幂，因为它在代数闭域上是一个 $s$ 次幂。取这些非零展开的最小阶 $s j$，除去 $t^{sj}$ 后再模 $t^s$，右端是 $\sum_i c_i f_i$ 的展开，常数 $c_i$ 不全为零。基的线性无关性说明这个函数非零。它的极除子度至多 $a$，故在 $V$ 的零阶至多 $a<s$。这也是左边除去 $t^{sj}$ 后的精确阶，得 (2)。在另一张图上交换两个因子即可。$\square$

## 2. 选取一组可插值的横坐标

设 $E_*/k$ 是椭圆曲线，$T=E_*(k)$。用 $x$ 表示取负商的次数二函数，唯一极点是 $O$。取 $d>4$，在后文用 $s\ge512d^2$。考虑两种情形。

- $p$ 为奇数，$\#T\equiv4\bmod 8$。取 $\Omega=\{x(U):U\in4T,\ U\ne O\}$。
- $p=2$，$\#T\equiv2\bmod4$。令 $Z$ 为 $T$ 中唯一的二阶点，取 $\Omega=\{x(U):U\in T\setminus\{O,Z\}\}$。

记 $J=\mathbb F_{q^d}$。给定非零多项式 $W,G\in J[X]$，次数至多 $2ds$。若 $W(z)=G(z^s)$ 对所有 $z\in\Omega$ 成立，则对次数大于四的任意几何数 $\xi$，有
$$
 [\operatorname{ord}_\xi W]_s\le a,\qquad
 [\operatorname{ord}_\xi G]_s\le a,\qquad
 a=\begin{cases}
  16d+4 & p\ne2,\\
  4d+2 & p=2 .
 \end{cases}
 \tag{4}
$$
这里的次数均相对于 $k$。在本节还可以把 $s\ge512d^2$ 换成 (1) 及 $a<s$，并允许任意正 $d$，只须所查的 $\xi$ 不是相应函数的分歧值。

**奇特征的覆盖。** 令 $H_4=T[4]$，其阶为四。取商 $\lambda:E_*\to C=E_*/H_4$ 并取对偶同源 $\psi:C\to E_*$。两个同源都可分，且在 $k$ 上定义。记 $\pi_*$ 为 $E_*$ 的 $q$ 次 Frobenius。因为 $q\equiv1\bmod4$ 且 Frobenius 迹为 $q+1-\#T\equiv2\bmod4$，其特征方程给出
$$
 (\pi_*-1)^2=0\quad\text{在 }E_*[4]\text{ 上}.
$$
因此 $(\pi_*-1)E_*[4]\subseteq H_4$，$\ker\psi=\lambda(E_*[4])$ 的四个点都在 $k$ 上有理。由 $\#C(k)=\#T$ 可知 $\psi(C(k))$ 的大小为 $\#T/4$。它包含 $\psi\lambda(T)=4T$，两者因而相等。这一步也覆盖 $H_4$ 非循环的情形。

置 $f=x\circ\psi$ 和 $D=(4d+1)\psi^*[O]$。则 $D$ 的次数为 $16d+4$。$W(f)$ 的极除子至多为 $4ds\,\psi^*[O]$，故在 $D$ 的支撑上作为 $(s+1)D$ 的截面为零。对 $G(f')$ 同理，其中 $f'$ 只对 $f$ 的定义系数取 $s$ 次幂。在两图相交处，题设正好使这两个截面相容。因此可用第 1 节引理。在有限分歧值之外 $f$ 无分歧，上拉不改变零阶。有限分歧值来自非零二扭点的横坐标，次数至多三。故 (4) 成立。

**特征二。** 取 $C=E_*$，$f=x$，$D=(4d+1)[O]+[Z]$。在 $Z$ 处多允许的一个极点使两截面都取零，另外的检查相同。两种情形下 Hasse 界均给出
$$
 \#C(k)\ge(s-1)^2,\qquad
 |\Omega|\ge(s-1)^2/8-2 .
$$
所以 $s\ge512d^2$ 时 (1) 成立，$|\Omega|>2ds$，且 $a+2<\lfloor s/2\rfloor$。使用 $s$ 次幂后的坐标集 $\Omega^{(s)}$ 也具有相同的结论。

## 3. 从公共幂表确定指数

给定 $\beta\in J$，$[k(\beta):k]=d$，以及
$$
 R(z)=\lambda(1+\beta z)^x,\qquad z\in\Omega,\qquad
 0\le x<N=q^d-1,\quad \lambda\in J^\times .
 \tag{5}
$$
乘子未知。令 $x=\sum_{i<d}(sa_i+b_i)q^i$，两种数位均在 $[0,s)$，并写
$$
 f_i(X)=1+\beta^{q^i}X,\quad
 g_i(X)=1+\beta^{s q^i}X,\quad
 F_0=\prod_i f_i,\quad F_1=\prod_i g_i .
$$
每一族内部的根两两不同。解下列关于 $D,A\in J[X]$ 的线性系统。
$$
 D(z^s)=R(z)A(z)\quad(z\in\Omega),\qquad
 D(0)=1,\qquad \deg D,\deg A\le ds .
 \tag{6}
$$
为说明相容性，取 $D=\prod_i g_i^{a_i+1}$ 及 $A=\lambda^{-1}\prod_i f_i^{s-b_i}$。实际求解不必知道这些数位。任一解都有 $A\ne0$，否则 $D$ 的零点过多。

记 $\nu_i,\mu_i$ 分别为 $D,A$ 在 $g_i,f_i$ 根处的重数。对于任意解，置
$$
 W=D\prod_i g_i^{s-a_i},\qquad
 G=\lambda A\prod_i f_i^{b_i+1}.
$$
由 $F_0(z)^q=F_0(z)$，在 $\Omega$ 上有 $W(z^s)=G(z)$。两者次数至多 $2ds$。式 (4) 给出
$$
 [\nu_i-a_i]_s\le a,\qquad [\mu_i+b_i+1]_s\le a .
 \tag{7}
$$

**平移。** 取 $c=\lfloor s/2\rfloor$，令
$$
 H=\sum_{i<d}\big(s[c-\nu_i]_s+[c+\mu_i+1]_s\big)q^i.
$$
将 $R(z)$ 乘以 $(1+\beta z)^H$。新指数为 $x'=[x+H]_N$。在模 $s^{2d}-1$ 的加法中，最低位的初始进位为 $1_{x+H\ge N}$，丢掉末端进位。各位收到的进位为零或一。由 (7)，平移后的高、低数位分别在 $[c-a,c+1]$ 和 $[c,c+a+1]$ 内，两个区间都不跨越 $[0,s)$ 的边界。

**精确读出。** 对新表重解 (6)，这次在解中使 $\deg D$ 最小。暂用 $a_i,b_i,W,G$ 表示平移后的量。$W$ 和 $G$ 在上述各自根处的阶分别至少为 $s-a_i>a$ 和 $b_i+1>a$，由 (4) 都至少为 $s$。因而 $F_1^s\mid W,F_0^s\mid G$。又由
$$
 F_1(z^s)=F_0(z)^s,\qquad F_1(z^s)^s=F_0(z)
$$
可将 $(W,G)$ 分别换成 $(W/F_1,G/F_0^s)$ 和 $(W/F_1^s,G/F_0)$，两组都满足相同的求值等式。若某个阶恰为 $s$，其中一组会出现 $s-1$ 的阶，违反 (4)。故各阶至少为 $s+1$，即
$$
 \prod_i g_i^{a_i+1}\mid D,\qquad
 \prod_i f_i^{s-b_i}\mid A .
$$
已给出的特解达到下界，归一化和次数最小性因而确定 $D$。再由求值点数与表值非零确定 $A$。从重数读出新指数，减去 $H$ 即得 $x$。寻找最低次数可逐次增加允许的次数，做多项式次消元。

特别地，对任一 $z_0\in\Omega$，比值 $(1+\beta z)/(1+\beta z_0)$ 生成 $J^\times$。否则它们生成的群的阶 $b$ 小于 $N$，取指数 $b$ 与取指数零、改变公共乘子会给同一张表，违背唯一性。

## 4. 辅助曲线及可计算的商

回到 $F=\mathbb F_{p^m}$。若 $m<4$，直接枚举所需时间已为 $p^{O(1)}$。否则取
$$
 d=2m,\qquad s=p^e\quad\text{为不小于 }512d^2\text{ 的最小 }p\text{ 次幂},
 \qquad q=s^2,\quad k_i=\mathbb F_{q^i},\quad k=k_1,\quad J=k_d.
$$
则 $F\subset J$。令 $M=p^m-1=S_0 L$，将所有不超过 $2q$ 的素因子的完整素数幂放入 $S_0$。试除即可，不分解 $L$。若 $L=1$ 只用第 9 节的逐位算法。以下假设 $L>1$，记
$$
 R=\mathbb Z/L\mathbb Z,\qquad
 \widehat R=\mathbb Z/L^2\mathbb Z,\qquad u=s\bmod L .
$$
有 $u^2=q$ 和 $u^d=1$。$2,d,q,q\pm1$ 及 $k$ 上椭圆曲线的点数在两个环中均为单位。令 $b_*=s^d-1$。在模 $L^2$ 时 $b_*^2=0$，而
$$
 b_*/L\equiv 2eS_0\bmod L
$$
为单位，因为 $s^d=(1+S_0L)^{2e}$。在 $\widehat R$ 中取
$$
 \widehat u=s-b_*/(d s^{d-1}),\qquad z_*=\widehat u^2.
$$
则 $\widehat u^d=1$，$q-z_*=2q b_*/d$ 是 $L$ 乘单位，$q-z_*^{-1}$ 模 $L$ 等于 $(q^2-1)/q$，也是单位。

**选择辅助曲线。** 取大于 $q$ 的前两个 $8d^2$ 的倍数之一 $M_E$，要求 $p\nmid q+1-M_E$。若 $p\mid8d^2$ 两个都可用，否则至少一个可用。因 $M_E-q\le16d^2$，所指定的迹在 Hasse 区间内。由 [Waterhouse 定理 4.1](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf#page=17) 有普通椭圆曲线 $E/k$ 满足 $\#E(k)=M_E$。点群至多有两个不变因子，由 $d^2\mid M_E$ 知指数是 $d$ 的倍数。枚举小域上的长方程与点即能选到 $E$ 和一个 $d$ 阶循环子群 $H$。

以 $\pi$ 表示 $E$ 的 $q$ 次 Frobenius。取[商同源](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf#page=5) $\varphi:E\to E_1=E/H$，记 $G=E_1(k),\ K=\varphi(E(k))$，$\pi_1$ 为 $E_1$ 上的 Frobenius。对 $V\in G$ 取 $\varphi Y=V$，则 $(\pi-1)Y\in H$ 不依赖提升。这个映射的核为 $K$，且 $|G|=M_E$，故 $G/K\simeq H$。枚举得到一个陪集生成元 $R_*$，并以
$$
 \iota:G\to\mathbb Z/d\mathbb Z,\qquad
 \iota(jR_*+V)=j\bmod d\quad(V\in K)
$$
记商坐标。取 $\varphi P=R_*$。则 $Q=\pi P-P$ 生成 $H$，且 $\pi^i P=P+[i]Q$。$\alpha=x(P)$ 的次数恰为 $d$。若 $\pi^iP=-P$ 则 $[2]P$ 在 $k$ 上有理，推出 $[2]Q=O$，矛盾。因此横坐标不缩短轨道。

**扭曲。** 以 $E_*,X$ 分别表示 $E,E_1$ 对取负的二次扭曲，在 $k_2$ 上与原曲线认同。于是
$$
 T=\ker(\pi+1),\quad T_1=\ker(\pi_1+1),\quad
 \Gamma=E_1(k_2),\quad \sigma=-\pi_1,\quad
 j(t)=\iota(t-\sigma t)\quad(t\in\Gamma).
$$
此处 $\sigma$ 是 $X$ 上的 Frobenius。原曲线的 $x$ 坐标在取负下不变，故在扭曲上仍给出 $k$ 有理的次数二函数。
有 $\#T=\#T_1=2(q+1)-M_E$，在奇特征下模八为四，特征二下模四为二。由 $\pi_1^2-1$ 的可分分解得 $|\Gamma|=|G|\,|T_1|$，从而
$$
 (1+\sigma)\Gamma=T_1,\qquad (1-\sigma)\Gamma=G .
$$
令 $T_0$ 为 $T_1$ 的奇数阶部分，即奇特征下的 $4T_1$ 或特征二下的 $2T_1$。对第 2 节每个 $z\in\Omega$，取 $x(U_z)=z$ 的相应 $U_z\in T$，则
$$
 \varphi U_z\in T_0\setminus\{O\}.
 \tag{8}
$$
奇特征时 $U_z\in 4T$ 且 $T\cap H=H[2]$，即得。特征二时 $\varphi T$ 的阶为 $\#T/2$，恰为 $T_0$，被排除的两个点是核。乘二在 $T_0$ 上可逆。

## 5. 一个投影到标量表的线性系统

下文把 $X$ 的几何点写作 $E_1$ 的点，使用扭曲上的有理结构。选
$$
 b\in T_1\setminus 2T_1,\qquad
 \omega\in\Gamma,\quad\omega+\sigma\omega=b,\qquad
 c_b=\omega-\sigma\omega\in G .
$$
不要求 $b$ 的阶为二。在属一曲线上，次数二、点和 $e$ 的完整线性系给出次数二映射，纤维为 $[t]+[e-t]$。方括号在除子内表示点的形式符号。可用三次平面曲线上过 $-e$ 的直线束并去掉固定点，$e=O$ 时用横坐标。两个不同的纤维对合给出不同线束。其乘积映射分离点，且没有公共分歧点。四个乘积截面线性无关，否则两个次数二映射会相差射影变换。由 Riemann–Roch，它们给出完整的次数四嵌入。

取 $E_1$ 上的次数二映射 $F_b$，纤维点和 $R_*-c_b$，定义在 $k$ 上。写
$$
 \jmath(t)=(f_+(t),f_-(t))=(F_b(t-\omega),F_b(t-\omega+R_*)).
$$
在 $X$ 上两束的点和为 $b\pm R_*$，因 $[2]R_*\ne O$ 而不同。通过 Segre 嵌入得到曲面 $\mathcal Q=\mathbb P^1\times\mathbb P^1\subset\mathbb P^3$ 上的一条 $(2,2)$ 曲线。它的有理结构为 $(x,y)\mapsto(y^q,x^q)$，由 $\sigma t-\omega=-\pi_1(t-\omega)-c_b$ 及 $F_b$ 的对合可验。以 $\mathcal P=\mathbb P^1(k_2)$ 标记曲面的有理点 $(x,x^q)$。曲线上有理点 $t\in T_1$ 给出的互异标号 $z_t=f_+(t)$ 称为边界，其他标号称为内部。

**行和列。** 用 $\mathcal D$ 表示 $X$ 上点和为 $b$ 的次数二线性系的有理成员，写
$$
 v(t)=[t]+[b-t],\quad
 \mathcal N=\{t\in\Gamma:t+\sigma t=b\},\quad
 \rho=q+1.
$$
则 $|\mathcal D|=\rho$，$|\mathcal N|=M_E$。因 $b\notin2T_1$，$\mathcal D$ 中没有二重点，每项或由两有理点组成，或为 $t\in\mathcal N$ 的共轭点对。对每个 $r\in T_0\setminus\{O\}$，在同一张 $\mathcal D^2$ 网格上，取由
$$
 C_r(D,E')=\tau_{-r}D+\tau_r E'
 \tag{9}
$$
确定的平面 $H_r(D,E')$。$\tau$ 为点的平移。该截面次数为四、点和为 $2b$，故平面存在且唯一。两部分可能重合于一点，重数须保留。

平面在 $\mathcal Q$ 上由双线性式 $B$ 给出。取系数共轭并交换两个变量记为 $B^*$。因平面有理，可在 $k_2$ 上选定代表使 $B^*=B$。若 $B+B^*\ne0$ 则用此和，否则在奇特征下乘一个非零迹零元，在特征二下原代表已满足要求。代入 $(x,x^q)$ 得
$$
 e x^{q+1}+\lambda x+\lambda^q x^q+f,\qquad e,f\in k,\quad\lambda\in k_2 .
$$
齐次形式次数为 $\rho$。配成范数或迹后可知，根或为 $\rho$ 个互异有理标号，或为重数 $\rho$ 的单个有理标号。后种情形恰好是 $B$ 的秩为一，即切平面。记各根重数为 $n_x$。

**未知量。** 在 $R$ 上为 $a\in T_1$ 设 $d_a=d_{-a}$，为 $x\in\mathcal P$ 设 $p_b(x)$。令
$$
 \theta_b(t)=u^{-j(t)}d_{b-t-\sigma t}.
$$
加入以下两组齐次线性方程，分别遍历 $t\in\Gamma$ 及所有式 (9)。
$$
 \begin{aligned}
 p_b(f_+(t))&=\theta_b(t)+\theta_b(b+R_*-t),\\
 \sum_{x\in\mathcal P} n_x p_b(x)&=\sum_{t\in C_r(D,E')}\theta_b(t).
 \end{aligned}
 \tag{10}
$$
右侧按重数计。第一式给出边界值 $p_b(z_t)=(1+q^{-1})d_{b-2t}$。目标是取出全部 $a\in T_0\setminus\{O\}$ 的标量坐标。

## 6. 真实的乘法对数给出一个解

任取满同态 $\Lambda:J^\times\to R$。它消去 $k^\times$。以下用它证明有解，构造方程无须计算它。对 $U\in E(k_4)$，取 $k$ 有理函数 $f_U$ 满足
$$
 \operatorname{div} f_U=M_E\left(\sum_{i=0}^3 [\pi^i U]-4[O]\right).
$$
该除子的类是 $k$ 上有理的次数零类，乘 $M_E$ 后确实为零。置 $w^0(U)=\Lambda(f_U(P))/(4M_E)$，求值避开除子因 $d>4$。若 $f\in k(E)^\times$ 的除子支撑在 $E(k_4)$，则 $\prod_U f_U^{\operatorname{ord}_U f}$ 与 $f^{4M_E}$ 同除子。又 $f_U(\,\cdot+Q)$ 与 $f_{U-Q}/f_{-Q}$ 同除子。结合 $\pi P=P+Q$，可知
$$
 \begin{aligned}
 w_E(U)&=w^0(U)+w^0(-Q)/(q-1),\\
 w_E(\pi U)&=w_E(U),\qquad w_E(U+Q)=q^{-1}w_E(U),\\
 \Lambda(f(P))&=\sum_U\operatorname{ord}_U(f)\,w_E(U).
 \end{aligned}
 \tag{11}
$$
增加常数不改变最后一式。

因 $\pi-1$ 消去 $H$，有可分同源 $\nu:E_1\to E$ 使 $\nu\varphi=\pi-1$，$\varphi\nu=\pi_1-1$。于是 $\ker\nu=K$，且 $V\in G$ 时 $\nu V=[\iota(V)]Q$。令 $w(U)=w_E(\nu U)$。它在 $\pi_1$ 下不变，在平移 $V\in G$ 后乘以 $q^{-\iota(V)}$。对 $g\in k(E_1)^\times$ 且除子支撑在 $E_1(k_4)$，沿 $\nu$ 取函数域范数，利用范数除子为推前，得
$$
 \sum_U \operatorname{ord}_U(g)w(U)=
 \Lambda\left(\prod_{\nu Y=P}g(Y)\right).
 \tag{12}
$$
右边纤维上每个 $Y$ 都有 $\pi_1Y-Y=R_*$，次数为 $\operatorname{ord} R_*\ge d$，因而不会遇到零极点。整个乘积在 $J^\times$ 内。

对 $a\in T_1$ 取 $U\in\Gamma$ 使 $\pi_1 U-U=a$。令 $d_a=u^{1+j(U)} w(U)$。换一个提升相差 $V\in G$，则 $j$ 增加 $2\iota(V)$，抵消 $w$ 的变化。换成 $\pi_1 U$ 得 $d_{-a}=d_a$。由 $U=t-\omega$ 得
$$
 \theta_b(t)=u^{1-\iota(c_b)} w(t-\omega).
$$
令 $p_b(x)$ 为 $u^{1-\iota(c_b)} w$ 在 $F_b^{-1}(x)$ 上按重数之和。这些纤维都在 $E_1(k_4)$ 中，给出 (10) 第一式。

为证第二式，比较 $E_1$ 上两个函数
$$
 B(F_b(U),F_b(U)^q),\qquad
 B(F_b(U),F_b(U+R_*)).
$$
它们在 (12) 的整个纤维上取相同值，系数共轭后仍然如此。各乘自身的系数共轭以得到 $k$ 有理函数。记 $F_b$ 的极除子为 $Z_\infty$。乘共轭以前，两个函数的除子分别为
$$
 \sum_x n_x F_b^*[x]-(q+1)Z_\infty,\qquad
 \tau_{-\omega}C_r(D,E')-Z_\infty-\tau_{-R_*}Z_\infty .
$$
这是截面除子之差，允许相消和无穷远处的根。各支撑点均在 $E_1(k_4)$。两处减去的项总权相等，因为平移 $-R_*$ 将 $w$ 乘 $q$。系数共轭不改变总权，故用 (12) 后除二，再乘 $u^{1-\iota(c_b)}$ 即得 (10) 第二式。

最后对 $U_0\in T$ 取 $\nu U=U_0$。有 $\pi_1 U-U=\varphi U_0\in T_1$，故 $\pi_1^2 U=U$。又 $U+\pi_1 U\in K$，故 $j(U)=0$。将 (11) 用于 $x-x(U_0)$，利用 $w_E(-U_0)=w_E(\pi U_0)$，对 $U_0\ne O$ 得
$$
 2u^{-1}(d_{\varphi U_0}-d_O)=\Lambda(\alpha-x(U_0)).
 \tag{13}
$$

## 7. 加权比较的三条恒等式

本节证明 (10) 任意解在指定坐标上都与真解成比例。记
$$
 \mathcal S=\{(v(t),v(t-R_*)): t\in\mathcal N\},\qquad
 P_r(t)=(f_+(t-r),f_-(b-t-r)).
$$
这 $M_E$ 对标号互异。若两个参数给出同一第一项，只能是 $t$ 和 $b-t$，再比较第二项就要求 $[2]R_*=O$，矛盾。

**切平面。** 平面 $H_r(D,E')$ 与 $\mathcal Q$ 相切当且仅当 $(D,E')\in\mathcal S$，对应切点为内部点 $P_r(t)$。事实上对任意几何 $t$，过 $P_r(t)$ 的两条母线在四次曲线上截出的两对点为
$$
 \{t-r,b+R_*-t+r\},\qquad\{b-t-r,t-R_*+r\}.
 \tag{14}
$$
它们的和正是 $H_r(v(t),v(t-R_*))$ 的截面。若 $t\in\mathcal N$，两母线共轭，四个交点都非有理。反之，若一个有理切平面截面中有有理曲线点，则它同时位于两条母线上，因而出现至少两次。式 (9) 每部分都无二重点，故两部分都含有该点，从而四点全有理。这与第一条母线上两点之和为 $b+R_*\notin T_1$ 矛盾。于是两部分都是共轭点对，取第一部分在第一条母线上的点为 $t-r$，由共轭性和纤维点和即得 (14) 与 $t\in\mathcal N$。

**网格和权。** 令 $W$ 为网格上的对角阵，对角元 $W_{D,E'}=1+q\,1_{(D,E')\in\mathcal S}$。在 $\widehat R$ 中置
$$
 \chi(t)=\widehat u^{-j(t)},\qquad
 h_0(D)=\sum_{t\in\mathcal N,\ v(t)=D}\chi(t),\qquad
 \Psi(D,E')=\frac{h_0(D)+h_0(E')}{W_{D,E'}} .
$$
在 $\mathcal N$ 上平移 $R_*$ 将 $\chi$ 乘以 $z_*^{-1}$。因 $q\pm1$ 为单位，对 $l=\pm1,\pm2$ 有 $\sum_{t\in\mathcal N}\chi(t)^l=0$。共轭两项互逆，故
$$
 \sum_D h_0(D)=0,\qquad \sum_D h_0(D)^2=M_E.
$$

令 $M_r$ 的行标为网格，列标为 $\mathcal P$。内部列取点在平面中的指示量。边界列 $z_t$ 取
$$
 M_r(D,E';z_t)=(I+J')/\rho-IJ',\qquad
 I=1_{D=v(t+r)},\quad J'=1_{E'=v(t-r)} .
 \tag{15}
$$
由 (10) 可得
$$
 M_r p_b=d_{2r}\Psi\quad\bmod L .
 \tag{16}
$$
非切平面在边界点的关联量是 $I+J'-IJ'$。右边每次有理点出现给出 $d_{b-2t}=q p_b(z_t)/\rho$，移项后就是 (15)。非有理点对分别给出 $d_{2r} h_0(D)$ 和 $d_{-2r}h_0(E')$。切平面没有边界项，单根的重数为 $\rho$，两边同时除 $\rho$。这正是 $\Psi$ 中分母的来源。

需要在 $\widehat R$ 中证明
$$
 \begin{aligned}
 M_r^{\mathsf T}W\Psi&=0,\\
 \Psi^{\mathsf T}W\Psi&=(2M_E/\rho)(q-z_*)(q-z_*^{-1}),\\
 M_r^{\mathsf T}W M_{r'}&=M_{r'}^{\mathsf T}W M_r \qquad(r'\ne\pm r).
 \end{aligned}
 \tag{17}
$$
第二式可直接计算。先把未校正的平方和算成 $2\rho M_E$，再扣掉
$$
 \frac q\rho\sum_{t\in\mathcal N}
 \left((1+z_*)\chi(t)+(1+z_*^{-1})\chi(t)^{-1}\right)^2
 =\frac{2qM_E}{\rho}(2+z_*+z_*^{-1}).
$$
由第 4 节，第二式的结果为 $L$ 乘单位。

**平面评价。** 选定线性束的齐次坐标。有一个四维线性同构 $F_r$ 把环境空间向量映到二阶矩阵，使得
$$
 x\in H_r(D,E')\iff D^{\mathsf T} F_r(x)E'=0,\qquad
 F_r(\jmath(t))\sim\ell(t+r)\otimes\ell(t-r).
 \tag{18}
$$
这里 $x$ 代表曲面上的点，$\ell(t)$ 是在 $v(t)$ 消失的一次式，$\sim$ 表示相差非零倍数。两个平移后的线束有相异的点和 $b-2r,b+2r$，其四个乘积截面构成环境线性系的基。对偶化即得 (18)，可在 $k$ 上选取线性提升。

二次曲面 $\det F_r=0$ 包含四次曲线，且与 $\mathcal Q$ 不同。否则两母线族在曲线上诱出的点和必须为同一对，而 $R_*\notin T_1$。所以 $\det F_r$ 在 $\mathcal Q$ 上的零除子恰为该 $(2,2)$ 曲线。内部列因而是一张射影变换的图，每行每列的和为一。由 (15)，边界列的行列和均为 $1/\rho$。与 $W\Psi$ 配对即得 (17) 第一式。

## 8. 相交数及模平方比较

取 $r'\ne\pm r$，写 $B_0(A,B)=\det(A+B)-\det A-\det B$。有
$$
 \begin{aligned}
 B_0(F_r(x),F_{r'}(y))&=B_0(F_{r'}(x),F_r(y)),\\
 \det F_r(x)\det F_{r'}(y)&=\det F_{r'}(x)\det F_r(y)
 \qquad(x,y\in\mathcal Q).
 \end{aligned}
 \tag{19}
$$
第二式来自两个行列式在 $\mathcal Q$ 上同除子。为证第一式，先取 $x=\jmath(t),y=\jmath(w)$，$w\in T_1$。两侧各自为零的条件相同，即
$$
 t-w=\pm(r-r')\quad\text{或}\quad t+w=b\pm(r+r').
 \tag{20}
$$
这是两个秩一矩阵的第一因子或第二因子成比例的判据。四个 $t$ 互异，且不同于 $w$。同一组的两个符号给不同值，因为 $T_0$ 阶为奇数。两组若重合，取两式之差就会给出 $b\in2T_1$。同理第二组不能命中 $t=w$。这里仅用 $2w\in 2T_1$。例如在阶为四的分量上，$2w$ 可能落在 $T_0$ 以外。两侧之差还在 $t=w$ 处由对称性为零。一次式在四次曲线上有五个零点，只能恒零。再由 $|T_1|>4$，这些 $y$ 张成整个环境空间，第一式成立。

**重合的射影变换。** 对内部点 $x,y$，有
$$
 F_r(x)\sim F_{r'}(y)
 \quad\Longleftrightarrow\quad
 (x,y)=(P_{r'}(t),P_r(t))\quad\text{对某个 }t\in\mathcal N .
 \tag{21}
$$
右边故意交换了两个下标。若存在，这个 $t$ 唯一。

为证明它，对 $x=(x_+,x_-)$ 置 $U_r(x)=\tau_r f_+^*[x_+]$。记 $\mathcal R(t)=b-\sigma t$，只把 $\sigma$ 看成几何点的 Galois 置换，按原重数作用在除子上。则 $v(t)^{\mathsf T}F_r(x)v(t-R_*)$ 作为 $t$ 的截面，其零除子为
$$
 U_r(x)+\mathcal R(U_r(x)).
 \tag{22}
$$
事实上式 (14) 对每个几何参数给出的切平面，与 (18) 代入 $v(t),v(t-R_*)$ 的平面相同。两组平面坐标均无共同零点，故局部相差单位，保留了重数。相应两因子分别在 $f_+(t-r)=x_+$ 与 $f_-(b-t-r)=x_-$ 处为零，第二个除子恰由第一个按 $\mathcal R$ 换点得到。又 $v(t),v(t-R_*)$ 两束点和不同，故二阶矩阵映入截面空间是单射。于是矩阵成比例等价于 (22) 的两个除子相等。

置 $U=U_r(x),V=U_{r'}(y)$，其点和分别为 $b+R_*+2r,b+R_*+2r'$。若 $U+\mathcal R(U)=V+\mathcal R(V)$ 且 $U,V$ 无公共点，则 $U=\mathcal R(V)$，点和给出 $2r=-2r'$，矛盾。因此公共部分的次数恰为一。写 $h=r-r'$，有 $U=[A]+[w]$，$V=[A]+[w-2h]$。约去公共项及其像即得 $\mathcal R(w)=w-2h$。令 $t=w-h$，则 $t+\sigma t=b$ 且 $\sigma^2t=t$。由 $w-r=t-r'$ 得 $x=P_{r'}(t)$，同理 $y=P_r(t)$。公共部分唯一，故 $t$ 唯一。反向取 $w=t+h,A=b+R_*-t+r+r'$ 即还原两个除子，得 (21)。

**逐项比较。** 在两列对应的网格上先给每个格子权一，再对 $\mathcal S$ 加权 $q$。令 $A=F_r(x), B=F_{r'}(y)$，取有理提升。

- 两列均为内部列时，普通交点数等于 $A^{-1}B$ 的有理特征直线数。用 $\det A$ 乘其特征值后，得到多项式
  $$
   Z^2-B_0(A,B)Z+\det A\det B.
   \tag{23}
  $$
  非标量矩阵的特征直线数就是 (23) 在 $k$ 中不同根的数目。若为标量矩阵，(23) 只有一个不同根，另加 $q$ 条直线。因此普通交点数是不同根数加 $q\,1_{A\sim B}$。再由 (21) 和切点判据，额外权贡献恰为 $q\,1_{F_{r'}(x)\sim F_r(y)}$。两项一并交换，而根数由 (19) 保持。这个计数不要求特征为二。
- 只有一列为边界列时，没有额外权。由 (15) 得 $2/\rho-1_{B_0(A,B)=0}$。实际上把秩一矩阵换基为只有左上角非零，指定交点在另一张图上恰要求另一矩阵的右下角为零。
- 两列均为边界列时，记 $e_+=1_{v(t+r)=v(w+r')}$ 及 $e_-=1_{v(t-r)=v(w-r')}$。直接展开得 $2/\rho^2-(e_++e_-)/\rho+e_+e_-$。由 (20) 的互斥性知 $e_+e_-=0$ 且 $e_++e_-=1_{B_0(A,B)=0}$。

这证明了 (17) 的第三式。所有交点数按整数计，分母只用 $\rho$ 的幂。

**模平方。** 取两个解 $(d,p_b),(d',p'_b)$ 并任意提升到 $\widehat R$。将两份 (16) 的误差按 $W$ 配对，因两误差都被 $L$ 整除，内积为零。用 (17) 去掉交叉项后，交换 $r,r'$ 再相减，得到
$$
 (d_{2r}d'_{2r'}-d_{2r'}d'_{2r})\,\Psi^{\mathsf T}W\Psi=0\pmod{L^2}.
$$
所以括号模 $L$ 为零。$r'=\pm r$ 时由标量坐标的对称性也成立。因 $T_0$ 上可除二，标量投影的所有二阶小行列式都为零。

## 9. 求解、成本与乘法群结论

在 (13) 中取 $\beta=-1/\alpha$，固定 $z_0\in\Omega$，则真解 $d^*$ 满足
$$
 2u^{-1}(d^*_{\varphi U_z}-d^*_{\varphi U_{z_0}})
   =\Lambda\left(\frac{1+\beta z}{1+\beta z_0}\right).
$$
由第 3 节的生成性，右端生成 $R$ 的单位理想。故可取 $c_a$ 使 $\sum_a c_a d^*_a=1$，下标仅在 $T_0\setminus\{O\}$ 中。第 8 节的小行列式给出任一投影 $d'$ 满足 $d'_{a'}=(\sum_a c_a d'_a)d^*_{a'}$。所以投影是自由循环模。只用 (16) 和标量对称性也可得到同一投影，因为真解满足这些方程，而比较不需要其他方程。

**在合数模下选生成元。** 设共有 $c$ 列，从单位阵 $B$ 起步，使其像为已处理行的齐次解模。新行 $v$ 到来时，用整数扩展 Euclid 的幺模列变换 $U$ 把 $vBU$ 变成 $(r,0,\ldots,0)$。令
$$
 B\ \longleftarrow\ BU\operatorname{diag}(L/\gcd(L,r),1,\ldots,1).
$$
这正好保留满足新约束的像。每步都可把矩阵元模 $L$ 约化。最后遍历 $B$ 的投影列，从剩余模数 $l=L$ 开始，遇到标量坐标 $z$ 就取 $l'=\gcd(l,z^{\lceil\log_2 L\rceil})$。在 $l/l'$ 上该列已是生成元，保留非平凡的这个模数，再把 $l$ 换成 $l'$。两个因子互素。因为投影含有原始向量 $d^*$，最终必有 $l=1$。逐坐标用中国剩余定理得到生成元 $d'$。于是对同一个未知单位 $\kappa$，可算出
$$
 b_z=2u^{-1}(d'_{\varphi U_z}-d'_{\varphi U_{z_0}})
   =\kappa\Lambda\left(\frac{1+\beta z}{1+\beta z_0}\right).
 \tag{24}
$$

**使用表。** 在证明中任取 $F^\times$ 的生成元 $\gamma$，令 $\Lambda=\log_\gamma\circ\operatorname{Norm}_{J/F}\bmod L$，它是满射。对输入 $w=g,h$，分别记 $x_w=[\kappa\log_\gamma w]_L$。则
$$
 w^{S_0 b_z}=\left(\frac{1+\beta z}{1+\beta z_0}\right)^{(N/L)x_w}.
$$
这可由范数为 $N/M$ 次幂并比较模 $M$ 的指数直接验证。已知左边的表，用第 3 节恢复 $(N/L)x_w$，整除得到 $x_w$。不需要 $\gamma,\Lambda,\kappa$ 的实际值。解线性同余 $x_g i\equiv x_h\bmod L$，周期为 $L/\gcd(x_g,L)$。对每个 $\ell^e\parallel S_0$，将两个输入升至 $M/\ell^e$ 次幂求投影，逐次乘 $\ell$ 次幂确定基点阶。再从低位向高位恢复，每位只平行比较 $\ell$ 种可能，若无解则记录失败。所有实际周期的积为 $\operatorname{ord}g$。全部成功时合并最小非负解。任一分量失败时也可给出阶，此时 $h^{\operatorname{ord}g}\ne1$。

**确定性位成本。** 所有枚举都在 $q^{O(1)}$ 范围内，因为 $q\le(512pd^2)^2$。大域 $J$ 中只做域运算及多项式计算。

- 小域 $k$ 及 $k_2$ 可用穷举不可约多项式构造。$E$ 的商可用不变函数 $x_1(U)=\sum_{h\in H}x(U+h)$、$y_1(U)=\sum_{h\in H}y(U+h)$ 求出。它们下降后仅在原点有二、三阶极点，极点处只有一项有极点。由 Riemann–Roch 将 $y_1^2$ 写成 $1,x_1,y_1,x_1^2,x_1y_1,x_1^3$ 的线性组合，给出商曲线的方程。可直接在二次函数域中保持有理分式，合并 $d$ 项后次数为 $O(d)$。
- $x_1$ 在取负下不变，是 $x$ 的次数 $d$ 有理函数。令其等于 $x_1(R_*)$，清分母后的多项式有根 $\alpha$，由第 4 节其次数为 $d$，故得到定义 $J$ 的不可约多项式。将给定的 $F$ 嵌入 $J$ 只需在 $J$ 中分裂一次输入模多项式。对无重因子多项式，用商环中 $v^p=v$ 的 $\mathbb F_p$ 线性方程求解空间。若有多个因子，这个空间含非标量，取一组基中的非标量与 $p$ 个常数逐个作差求最大公因式即可分裂。这里按 $p$ 的数值计费。
- 枚举 $E_1(k_2)$、两个线束和曲面有理点均为 $q^{O(1)}$。式 (9) 的平面按四个点的消失条件求出，若点重复则用一个局部参数附加一次项条件。直线束取值在固定点处可用切线，任一线性条件的局部展开只需常数阶。关联量可直接逐点试算。系统的行数为 $O(q^3)$，列数为 $O(q^2)$，所有矩阵元和指数的位长为 $(p+m)^{O(1)}$。第 3 节线性系统的行数至多 $q$，列数至多 $2ds+2$。
- 消元、模平方计算、试除、小素数幂分量以及从输入到输出的域表示转换全都在 $(p+m)^{O(1)}$ 位时间内完成。这里没有枚举 $J^\times$ 的根表，也没有对 $p^m-1$ 的未提取部分进行素因数分解。

至此得到开头的乘法群结论。

## 10. 超奇异曲线和另一类普通曲线

重新使用 $F=\mathbb F_{p^m}$ 表示输入域，$E/F$ 表示输入曲线。下面仅用第 9 节得出的乘法群算法与独立的扩域生成集证明。两个算法的复合具有同一类位复杂度界。

**超奇异情形。** 由[扩域生成集证明](transfer.md)第 6 节，可在 $(p+m)^{O(1)}$ 位成本内求一个 $1\le h\le24$ 及 $K'=\mathbb F_{p^{2mh}}$ 上的生成表 $\mathcal S$，满足
$$
 E(K')=E[A],\qquad A=p^{mh}-(-1)^{mh}.
$$
具体地，先在素域上取迹零曲线，其 $p^2$ 次 Frobenius 为 $[-p]$。由超奇异同源图的连通性，沿一个固定的、异于特征的小素数次同源走到同 $j$ 的模型。由于 Frobenius 是标量，在 $\mathbb F_{p^2}$ 上的这些商也保持这个性质。最后在至多 $24$ 次扩域上实现同构。生成集证明中对素域模型的模参数化、完整级下降、删点生成和小素数补齐都必须计入。只用图的连通性或求出同构不能代替它们。

这里 $p\nmid A$ 且 $A\mid |K'|-1$。对每个 $T\in\mathcal S$，取 [Weil 配对](https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=12)
$$
 g_T=e_A(P,T),\qquad h_T=e_A(Q,T).
$$
可用归一化 Miller 函数按二进制加法链计算。重合点或一项为 $O$ 时取一。其余情形下，中间的直线商若遇零极点，可分别保留阶与非零首项，用局部参数展开。非二扭点取 $x-x(T)$，在仿射二扭点处取 $y-y(T)$，在 $O$ 取 $-x/y$。直线与光滑三次曲线的交数至多三，常数阶展开足够。最终函数的除子只支撑在底点及 $O$。这些步骤允许 $A$ 为偶数或合数。

用第 9 节求 $\operatorname{ord}g_T$ 及 $g_T^{i_T}=h_T$，有一项无解即拒绝。否则合并 $i\equiv i_T\bmod\operatorname{ord}g_T$，不相容也拒绝。由生成性与完美性，这组同余等价于 $[i]P=Q$，共同周期恰为 $\operatorname{ord}P$。返回最小非负代表，原域和扩域中的点等式完全相同。因为 $[K':F]\le48$，各项总费用仍为 $(p+m)^{O(1)}$。

**普通情形的一个可检验条件。** 写 $Q_0=p^m$，假设 $j(E)\in\mathbb F_p$。给定搜索界 $B\ge1$，若每个异于特征且整除 $\operatorname{ord}P$ 的素数 $\ell$ 都有
$$
 \operatorname{ord}_\ell Q_0\le B ,
 \tag{25}
$$
则有 $(p+m+B)^{O(1)}$ 的确定性位时间算法。同样不需要知道 $\operatorname{ord}P$ 或分解。这个条件只要求每个素因子各自的嵌入度小，无须限制它们的最小公倍数。

由 Schoof 得到群阶，令 $N'$ 为其中素于特征的部分。按[原稿分量规约](../paper/algorithm.tex)分开特征幂。这里按 $p$ 的数值计费，在特征幂部分可直接逐位比较，每位至多试 $p$ 个候选。在余下的点上，从 $R'=N'$ 开始。对 $i=1,\ldots,B$，反复提取 $a=\gcd(R',Q_0^i-1)>1$，记录 $(i,a)$ 并令 $R'\gets R'/a$，直至这一 $i$ 无法再提取。令所有提取因子的乘积为 $D$。验证 $[D]P=O$，若未通过则此法的适用性未成立，可回退到一般算法。条件 (25) 保证通过。若 $[D]Q\ne O$ 则无解。

将 $D$ 的这些因子按[非互素分块归约](short-orders.md)第 1 节逐项处理。明确地，若当前消去数为 $ab$，先解基点与目标均乘 $b$ 后的 $a$ 分量，得到最小解 $x$ 及实际阶 $r_1$。以 $[r_1]P,Q-[x]P$ 为新输入，消去数为 $b$。其最小解 $y$ 给出原解 $x+r_1 y$，实际阶为 $r_1$ 乘新基点的阶。若目标不被相应消去数消去即可拒绝。

处理 $(i,a)$ 时，令 $K=\mathbb F_{Q_0^i}$。由[扩域生成集证明](transfer.md)定理 1 得 $E(K)$ 的生成表。由 [Bruin 的 Tate 配对定理](https://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf#page=1)，因 $a\mid |K|-1$，有完美配对
$$
 E(K)[a]\ \times\ E(K)/a E(K)\ \longrightarrow\ \mu_a(K).
$$
将生成表逐项放在第二个位置，再用第 9 节及广义中国剩余定理即可。此处只需第一输入有理且为 $a$ 扭点，未要求完整 $E[a]$ 在 $K$ 上有理。求值时可把第二个输入 $T$ 换为 $[T+S]-[S]$ 的除子表示，只须避开第一输入及 $O$。可从零点出发，逐次加上表中各点，直到出现五个不同点或生成的集合不再增大，若整个群不足五点则直接比较。中间的直线商仍沿用局部首项。所用域的绝对次数至多 $mB$，非平凡提取最多 $\log_2 N'$ 次，故成本如上。

## 11. 有限核对与适用范围

[两图插值检验](../../../../experiments/ec-dlog/research/test_graph_interpolation.py)从给定指数构造带公共乘子的表，用第四倍点的横坐标作样本。每轮把 $D(X^s)/R(X)$ 在样本多项式下取余，要求余式次数至多 $ds$，按列次序消元得到最小次数解。这与 (6) 等价。[检验记录](../../../../experiments/ec-dlog/research/test_graph_interpolation.log)包含 $s=49,81$，均取 $d=2$。分别有 294 和 838 个横坐标，式 (1) 的左侧为 52 和 2100。均直接核对了因子根不是分歧值。前者测试了环绕进位，后者同时满足 (1) 及居中移位的数值界。这里并未把这两组参数用于第 4 节的辅助曲线构造。

[奇特征矩阵检验](../../../../experiments/ec-dlog/research/test_odd_incidence.py)以 $\pi-1$ 本身为商同源，在 $q=19,23,27$ 的三个小域上构造 (16) 的整张矩阵。三个 $b$ 的阶为 $28,28,36$。逐个比较 (17) 中的加权 Gram 矩阵，另检查去掉切平面修正后的失败。三个系统的行数为 $1200,1728,3136$，列数为 $365,533,734$。在所取素模下，标量投影均为一维。用 $\pi P-P=R_*$ 的纤维构造扩域，并用幂运算独立核对投影给出的共同对数比例。详见[记录](../../../../experiments/ec-dlog/research/test_odd_incidence.log)。这些样例在比较公式里单独选取 $u^2=q\bmod L$，并非第 4 节的渐近参数。

上述计算检验了两个不同环节，尚无整套算法的实际规模计时或端到端形式化证明。第 10 节明确依赖另一份生成集论证。对大特征，按 $p$ 的数值计时可能比直接枚举目标群还大。对普通曲线，(25) 中的大嵌入度素因子仍可阻断配对转移。
