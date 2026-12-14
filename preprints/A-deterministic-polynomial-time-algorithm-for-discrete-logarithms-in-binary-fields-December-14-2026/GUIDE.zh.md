# 从幂表到离散对数

本导读说明论文中给出统一多项式时间的最短路线。先看[公开命题](../../lean/binary-dlog/formal/BinaryPT/PublicStatement.lean)和[总览](README.zh.md)，再按需对照相应章节。下文把英文论文里的 $e$ 留给底数的阶，$x$ 用于中间的待恢复指数。写 $[u]_v$ 表示模 $v$ 的最小非负代表。

## 一　先把任意目标化成一个共同指数

设 $n\ge4$，输入域 $F$ 是 $\mathbb F_2[T]$ 模一个 $n$ 次首一不可约多项式的商。选

$$
 d=2n,\quad s=2^{\lceil\log_2(32d)\rceil},\quad q=s^2,\quad
 k=\mathbb F_q,\quad k_i=\mathbb F_{q^i},\quad J=k_d .
$$

记 $M=2^n-1$、$N=q^d-1$。因为 $n\mid d\log_2 q$，有 $F\hookrightarrow J$ 和 $M\mid N$。试除至 $2q$，把 $M$ 中所有不超过 $2q$ 的素数所带的完整素数幂取出，写作 $M=S_0L$。于是 $\gcd(S_0,L)=1$。若 $L=1$，直接去第六节。$n<4$ 时直接枚举幂。

暂设已知 $\alpha\in J$ 在 $k$ 上次数恰为 $d$，并给定非零 $C\in k$ 和 $\eta\in\mathbb F_2$。令

$$
  \Omega=\{z\in k^\times:\eta+\operatorname{Tr}_{k/\mathbb F_2}(z+C/z)=1\}.
$$

取一个 $z_0\in\Omega$，令 $B_z=(\alpha+z)/(\alpha+z_0)$，$G_z=\operatorname N_{J/F}(B_z)$。设存在原根 $\gamma\in F^\times$ 及一个与 $z$ 无关的单位 $\kappa\bmod L$，使我们手里的表满足

$$
                    b_z=\kappa\log_\gamma G_z\pmod L .
$$

算法不需知道 $\gamma,\kappa$。对任意非零输入 $w$，写 $x_w=[\kappa\log_\gamma w]_L$。两边比较模 $M$ 的对数，得到

$$
 \begin{aligned}
 w^{S_0 b_z}
   &=G_z^{S_0 x_w}=B_z^{(N/L)x_w}\\
   &=\lambda(1+\beta z)^X,\qquad
 \beta=\alpha^{-1},\quad X=(N/L)x_w,\quad
 \lambda=(1+\beta z_0)^{-X}.
 \end{aligned}
$$

左边全都可计算。只要从样本里恢复 $0\le X<N$，精确除以 $N/L$ 就得到 $x_w$。用同一张表分别处理 $g,h$，所得 $x_g,x_h$ 至少在模 $L$ 意义下完全解决原题，因为只剩 $x_g j=x_h\bmod L$。共用比例会消掉。

剩下两件事都需要证明。其一是恢复 $X$ 时允许 $\lambda$ 未知。其二是能从域的次数和小域数据实际算出表 $b_z$。后一件事是从带建议算法走向统一算法的关键。

## 二　两次线性插值读出全部数位

详见[论文的插值证明](build/interpolation.tex)。给定 $R(z)=\lambda(1+\beta z)^X$，其中 $\lambda\ne0$。按 $q=s^2$ 进制把每位再分成两半，写

$$
 X=\sum_{i<d}(sa_i+b_i)q^i,\qquad 0\le a_i,b_i<s .
$$

这里 $b_i$ 是数位，与前节的表项 $b_z$ 分开。记 $\beta_i=\beta^{q^i}$、$f_i(Y)=1+\beta_iY$、$g_i(T)=1+\beta_i^sT$。对 $z\in k$ 有 $f_i(z)^q=f_{i+1}(z)$，下标循环，且 $f_i(z)^s=g_i(z^s)$。解下列线性系统。

$$
 D(z^s)=R(z)A(z)\quad(z\in\Omega),\qquad
 D(0)=1,\qquad \deg D,\deg A\le ds .
$$

存在一个特别解
$$
 D_*=\prod_i g_i^{a_i+1},\qquad
 A_*=\lambda^{-1}\prod_i f_i^{s-b_i}.
$$
代回时 $s$ 次幂正好把数位的高半移到另一侧。特别解写出来需要知道 $X$，它只用来保证方程可解。

### 为何任一解都携带数位信息

辅助引理是，若 $\deg W,\deg G\le2ds$、$W\ne0$，并在 $\Omega$ 上有 $W(t)=G(t^s)$，则对于每个非零几何点 $\xi$，

$$
                       [\operatorname{ord}_\xi W]_s\le4d+4.
$$

这条结论涉及重数除以 $s$ 后的余数，允许重数远大于 $4d+4$。证明有两步。

1. 把迹的指示函数写成 $U(T)+V(T^s)$。其中
   $U=\eta+\sum_{b=1,2,4,\ldots,s/2}(T^b+C^bT^{-b})$，$V$ 用 $C^s$ 替代 $C$ 且省去常数。把等式两侧乘以 $T$ 和指示函数，得模 $T^{q-1}-1$ 的恒等式。右边把 $T^{js+1}$ 换成 $T^{is+h+1}$，其中 $j=hs+i$、$0\le i<s$。所有余数于是集中在 $[0,2d+2)$ 或它经 $U$ 平移后的位置。左边来自指示函数中 $T^{q/4}$ 的一段与其他段相距超过 $s$。利用 $U$ 中 $T^{s/4}$ 平移出的那组余数可以单独提取系数，得到
   $TW=UA_1+B_1$，且 $A_1,B_1$ 的幂次模 $s$ 均落在 $[0,2d+2)$。准确的投影算子和绕回端点见[分离步骤](build/interpolation.tex)。
2. 在 $\xi$ 附近，先从两组系数中提出最低的公共 $s$ 倍阶零点，然后模 $(T-\xi)^s$。由于 $T^s-\xi^s=(T-\xi)^s$，余下成为 $UP+Q$，其中 $\deg P,\deg Q<2d+2$，两者不同时为零。令 $f=T+C/T$，则 $U^2+U=f^s+f$。乘上共轭因子并清掉 $T$ 的分母，得到
   $T(Q^2+PQ+(f(\xi)^s+f)P^2)$。其次数至多 $4d+4<s$。它不可能恒为零，因为 $f(\xi)^s+f$ 在零处有一阶极点，而一个有理函数的 $Z^2+Z$ 的任何极点都有偶数阶。于是剩下的局部阶至多 $4d+4$。

对方程的任意解，构造
$$
 W=D\prod_i g_i^{s-a_i},\qquad
 G=\lambda A\prod_i f_i^{b_i+1}.
$$
在样本上有 $W(z^s)=G(z)$。两边的次数至多 $2ds$。换元 $z\mapsto z^s$ 只是将迹参数 $C$ 与 $C^s$ 对换。令 $\nu_i,\mu_i$ 为 $D,A$ 在相应 $g_i,f_i$ 根处的重数，两个方向使用引理得到

$$
 [\nu_i-a_i]_s\le e_0,\qquad [\mu_i+b_i+1]_s\le e_0,\qquad e_0=4d+4 .
$$

### 如何从估计变成精确答案

把原样本乘以已知的 $(1+\beta z)^H$，其中
$$
 H=\sum_{i<d}\Big(s[s/2-\nu_i]_s+[s/2+\mu_i+1]_s\Big)q^i .
$$
新指数是 $[X+H]_N$。模 $N=s^{2d}-1$ 做循环进位时，每一位收到的进位只有零或一。新高半位落在 $[s/2-e_0,s/2+1]$，新低半位落在 $[s/2,s/2+e_0+1]$。

第二次插值时仍有相同的重数引理。沿用 $a_i,b_i$ 指新位。此时 $W$ 和 $G$ 在相应根处的阶都超过 $e_0$，所以都至少为 $s$。令 $F_0=\prod f_i$、$F_1=\prod g_i$。由于 $F_1(z^s)=F_0(z)^s$ 且 $F_1(z^s)^s=F_0(z)$，两对商
$$
                 (W/F_1,G/F_0^s),\qquad (W/F_1^s,G/F_0)
$$
仍满足样本等式。如果某个重数恰为 $s$，其中一对会出现 $s-1$，违反引理。因此所有相应重数都至少为 $s+1$，迫使 $D_*\mid D$、$A_*\mid A$。最小化 $\deg D$ 或 $\deg A$ 任一项就能取到特别解，归一化 $D(0)=1$ 消掉剩余常数。两组重数给出所有数位，最后减去 $H$。

还有一个随即得到的生成性结论。若全部 $B_z$ 生成的子群阶为 $u<N$，则 $(1+\beta z)^u$ 在样本上是常数。同一输入表就能同时解释成指数 $u$ 和零，违背恢复的唯一性。所以这些比值生成 $J^\times$，其有限域范数也生成 $F^\times$。
## 三　如何选到能制表的样本

参见[参数和商曲线](build/parameters.tex)及[曲线存在性](build/cm.tex)。取
$$
 m=4d\big(\lfloor q/(4d)\rfloor+1\big).
$$
则 $q<m\le q+4d$，迹 $q+1-m$ 为负奇数，平方小于 $q$。在这个区间，存在一条 $k$ 上有理点群循环且阶为 $m$ 的普通椭圆曲线。可以枚举找到形如
$$
            E:\quad y^2+xy=x^3+Ax^2+C^2,\qquad C\ne0
$$
的曲线以及一个 $d$ 阶有理点 $Q$。Lean 的 [BinaryCM.point_at_above](../../lean/binary-dlog/formal/BinaryCM/Realize.lean) 证明所需存在性，使用复格、闭合的二次同源链、特征二约化及有限域下降。求解算法只做有限枚举和域运算。

令 $\pi$ 为 $q$ 次 Frobenius，取满足 $\pi P=P+Q$ 的点 $P$，置 $\alpha=x(P)$。它的共轭点是 $P+iQ$。若某个共轭点等于 $-P$，则 $2P$ 有理，推出 $2Q=O$，与 $d\ge8$ 矛盾。所以 $\alpha$ 的相对次数为 $d$。实际构造先取商同源 $\varphi:E\to E_1=E/\langle Q\rangle$，在商曲线上选标记点 $R_*$，通过其原像的横坐标方程构造 $J$。选定符号后把生成元标为 $\pi P-P$。详见[显式构造](build/cost.tex)。

令 $T=\ker(1+\pi)$，即二次扭曲曲线的有理点群。取 $\eta=\operatorname{Tr}_{k/\mathbb F_2}(A)$。在非零横坐标 $z$ 处，曲线方程化为 Artin–Schreier 方程，右边为 $z+A+C^2/z^2$。取绝对迹便知 $T$ 的非零有限横坐标恰是前两节的 $\Omega$。每个 $z\in\Omega$ 可任选其上一个点 $U_z$。

在 $E_1$ 上记 Frobenius 为 $\pi_1$，令
$$
 \begin{gathered}
 G=E_1(k),\qquad K=\varphi E(k),\qquad R_*=\varphi P,\\
 \sigma=-\pi_1,\qquad \Gamma=E_1(k_2),\qquad
 T_1=\ker(1-\sigma),\qquad T_0=2T_1 .
 \end{gathered}
$$
$G/K$ 是由 $R_*$ 的像生成的 $d$ 阶循环群。令 $\iota:G\to\mathbb Z/d\mathbb Z$ 记录陪集下标，并令 $j(t)=\iota(t-\sigma t)$。这些都是小群中的枚举和匹配。$T_1$ 的阶为 $2(q+1)-m\equiv2\bmod4$，故 $T_0$ 为奇数阶群，倍乘在 $T_0$ 上可逆。$\varphi(T)=T_0$，且所有 $\varphi U_z$ 都在 $T_0\setminus\{O\}$。

## 四　圆方程为什么包含真对数

参见[方程与权重](build/circles.tex)。令 $R=\mathbb Z/L\mathbb Z$、$u=s\bmod L$。有 $u^2=q$、$u^d=1$。未知量分成两组。

| 未知量 | 下标 | 角色 |
|---|---|---|
| $d_a=d_{-a}$ | $a\in T_1$ | 只需其中 $a\in T_0\setminus\{O\}$ 的投影 |
| $p(x)$ | $x\in\mathbb P^1(k_2)$ | 辅助点的权重和 |

用 $b$ 表示 $T_1$ 中唯一的非平凡二阶点。把扭曲曲线 $X=E_1^{\rm tw}$ 以两个二次映射 $(f_+,f_-)$ 嵌入 $\mathbb P^1\times\mathbb P^1$，两映射的纤维点和分别为 $b+R_*$ 和 $b-R_*$。经 Segre 嵌入后，像是二次曲面上的四次曲线。曲面的有理点可以标作 $(x,x^q)$。其中来自曲线有理点的称为边界点。

记 $v(t)=[t]+[b-t]$，其有理取值组成一条射影直线 $\mathcal D$，共 $\rho=q+1$ 个元素。对 $r\in T_0\setminus\{O\}$ 和 $D,E'\in\mathcal D$，四次除子
$$
                  C'=\tau_{-r}D+\tau_r E'
$$
由唯一平面截出。该平面在曲面上的方程为双线性式 $B(X,Y)$。代入 $(x,x^q)$ 后得到一个圆，或者有 $\rho$ 个不同的有理点，或者只有一个重数 $\rho$ 的点。定义
$$
                  \theta(t)=u^{-j(t)}d_{b-t-\sigma t}.
$$
对每个纤维与每个平面，在 $R$ 上分别写出

$$
 \begin{aligned}
 p(f_+(t)) &=\theta(t)+\theta(b+R_*-t),\\
 \sum_x n_xp(x)&=\sum_{t\in C'}\theta(t),
 \end{aligned}
$$
其中 $t\in\Gamma$ 用于第一式，$n_x$ 是圆中点的重数，右边的除子也按重数求和。得到 $O(q^2)$ 个未知量、$O(q^3)$ 行，每行至多 $q+5$ 个非零项。填入这些系数没有用到任何待求的对数。

### 真解的存在性证明

固定抽象满射 $\Lambda:J^\times\to R$。因为 $q-1$ 可逆，它在 $k^\times$ 上为零。对 $U\in E(k_4)$，除子
$$
              m\left(\sum_{i=0}^3[\pi^iU]-4[O]\right)
$$
是主除子。取其有理函数，在 $P$ 处取值，应用 $\Lambda$ 并除以 $4m$，再作一次公共常数修正，得到权重 $w_E$。关键性质为
$$
 \begin{aligned}
 w_E(\pi U)&=w_E(U),\qquad w_E(U+Q)=q^{-1}w_E(U),\\
 \Lambda(f(P))&=\sum_U\operatorname{ord}_U(f)w_E(U)
 \end{aligned}
$$
其中 $f$ 定义在 $k$ 上且除子支撑于 $E(k_4)$。前述取值都合法，因为 $P$ 的次数 $d>4$。常数修正不改变第二行，主除子的总次数为零。

由于 $\pi-1$ 在 $\langle Q\rangle$ 上为零，存在 $\nu:E_1\to E$ 使 $\pi-1=\nu\varphi$。把权重拉回为 $w=w_E\circ\nu$。若 $\nu Y=P$，则 $\pi_1Y=Y+R_*$。这使得平面函数的两个取值方式，即代入 Frobenius 与代入平移，在整条纤维上相等。取范数、比较两侧除子，极点修正正好一致。于是由 $w$ 形成的纤维和与标量满足整个方程组。论文保留了无穷远点、重根及系数共轭的细节。

记此真解的标量为 $d^*$。对 $x+z$ 的除子 $[U_z]+[-U_z]-2[O]$ 应用权重公式，有
$$
 2u^{-1}(d^*_{\varphi U_z}-d^*_O)=\Lambda(\alpha+z).
$$
两式相减即可得到比值的对数。因此找到真解的任意单位倍就足够。更精确地说，只需在 $T_0\setminus\{O\}$ 上取得这样的倍数。接下来要排除其他可能的投影。
## 五　为什么投影恰为自由秩一

[割线比较](build/secants.tex)是统一制表的关键。一个容易出错的想法是要求整个关系矩阵在每个素数上都只剩一个自由度。这里允许辅助坐标有额外自由度。只控制最后读出的标量。

### 一张公共网格

把所有平面行放在同一个 $\mathcal D\times\mathcal D$ 网格中。每个 $r\in T_0\setminus\{O\}$ 有一个矩阵 $M_r$，列对应二次曲面的有理点。内点列是一个射影变换的图的指示函数，每行每列恰好一个 $1$。边界点 $z_t=f_+(t)$ 的列为
$$
 \frac{I+J'}{\rho}-IJ',\qquad
 I=[D=v(t+r)],\qquad J'=[E'=v(t-r)] .
$$
方括号在此表示指示函数。这项修正来自把纤维方程代入平面行。令 $W$ 为对角矩阵，普通格点的权为一，切平面对应格点的权为 $\rho$。切平面格点集合与 $r$ 无关，恰为
$$
           \{(v(t),v(t-R_*)):t+\sigma t=b\}.
$$

在 $\widehat R=\mathbb Z/L^2\mathbb Z$ 上把 $u$ 提升为
$$
             \widehat u=s-\frac{s^d-1}{d s^{d-1}}.
$$
因为 $s^d=(2^n)^{\log_2 q}$，有 $(s^d-1)/L\equiv S_0\log_2 q\bmod L$，是单位。故 $\widehat u^d=1$，$q-\widehat u^2$ 恰为 $L$ 乘一个单位，$q-\widehat u^{-2}$ 本身是单位。定义
$$
 h_0(D)=\sum_{\substack{t+\sigma t=b\\v(t)=D}}\widehat u^{-j(t)},\qquad
 \Psi(D,E')=\frac{h_0(D)+h_0(E')}{W_{D,E'}}.
$$
由方程直接得到 $M_rp=d_{2r}\Psi\bmod L$。在更高的精度下，矩阵满足

$$
 \begin{aligned}
 M_r^{\mathsf T}W\Psi &=0,\\
 \Psi^{\mathsf T}W\Psi &=\frac{2m}{q+1}(q-\widehat u^2)(q-\widehat u^{-2}),\\
 M_r^{\mathsf T}WM_{r'} &=M_{r'}^{\mathsf T}WM_r\qquad(r'\ne\pm r).
 \end{aligned}
$$

第一条来自网格中的行列和以及 $\sum h_0=0$。第二条由 $\sum h_0^2=m$ 和切平面的附加权算出。第三条需要按列比较交点数。两个内点对应的射影变换的图，通常有零、一或两个交点。若两变换重合，交点数从一个增加到 $q+1$，额外的 $q$ 恰好等于交换 $r,r'$ 后某个切平面格点的附加权。这个一一对应由曲线上的四次除子给出。涉及边界的情形另用上面的修正列计算。[重合引理与边界计数](build/secants.tex)给出全部退化情形。

### 模平方的比较

任选两组解 $(p,d)$、$(p',d')$，把所有坐标任意提升至 $\widehat R$。两个误差
$$
             M_rp-d_{2r}\Psi,\qquad M_{r'}p'-d'_{2r'}\Psi
$$
都在 $L\widehat R$ 内，所以它们的加权内积在 $\widehat R$ 中为零。展开后由第一条消去混合项，再写一遍交换 $r,r'$ 后的式子并相减，由第三条消掉点向量。剩下
$$
        (d_{2r}d'_{2r'}-d_{2r'}d'_{2r})\Psi^{\mathsf T}W\Psi=0
                              \pmod{L^2}.
$$
由第二条，内积系数是 $L$ 乘一个单位。故括号内的二阶子式在模 $L$ 下为零。$r'=\pm r$ 时由对称性直接成立。这个推理只对整数整除关系约去一次 $L$，没有在剩余环里求 $L$ 的逆。

把其中一个解选成真解 $d^*$。第二节的生成性和第四节的真值公式保证存在一组 $c_a$ 满足 $\sum c_a d_a^*=1$。利用所有二阶子式消失，对任意解 $d$ 有
$$
                 d_b=\left(\sum_a c_a d_a\right)d^*_b
                 \qquad(b\in T_0\setminus\{O\}).
$$
所以投影是 $R d^*$。映射 $R\to R d^*$ 是单射，因为 $c_a$ 给了左逆。因此它在合数模数下仍为自由秩一。这也是为什么不要求某个预定坐标在整个环上可逆。

## 六　怎样算出投影并返回最小答案

[合数环消元](build/solution.tex)可以只用扩展欧几里得算法。设已有各行的核由一个方阵 $B$ 的列生成，最开始取单位阵。对新行 $a$，用可逆列变换 $U$ 将 $aB$ 化为 $(r,0,\ldots,0)$。第一参数必须为 $L/\gcd(L,r)$ 的倍数，其他参数任取。因此把 $B$ 换为
$$
       BU\operatorname{diag}(L/\gcd(L,r),1,\ldots,1)
$$
就精确得到新核的生成元。该过程允许生成列之间有关联。

取这些列在目标标量位置的投影。当前模数从 $D=L$ 开始。遇到一项 $b$，令 $D'=\gcd(D,b^{\lceil\log_2L\rceil})$，幂用模运算计算。$D'$ 收集所有整除 $b$ 的素数在 $D$ 中的完整幂次。该列在 $D/D'$ 上有单位项，因而生成投影。保存这一部分，继续处理 $D'$。所有素数都被覆盖后，用中国剩余定理合成一个生成元 $d$。于是
$$
                b_z=2u^{-1}(d_{\varphi U_z}-d_{\varphi U_{z_0}})
$$
就是第一节所需的表。

对于大分量，令 $r=\gcd(x_g,L)$。相应的阶为 $L/r$。若 $r\nmid x_h$ 则无解，否则约去 $r$ 后解线性同余。对 $S_0$ 中每个已知素数幂 $p^a$，把 $g,h$ 取 $M/p^a$ 次幂，求出相应阶，再用 Pohlig–Hellman 逐位计算。各分量阶两两互素，乘积是底数的精确阶 $e$。若均有解，用中国剩余定理得到模 $e$ 的唯一解类，取最小非负代表。只要有一个分量失败，算完其余阶后返回 $e$ 和无解。因为 $F^\times$ 循环，所有满足 $w^e=1$ 的元素恰组成 $\langle g\rangle$，所以这时 $h^e\ne1$。
## 七　为什么计入制表后仍是多项式时间

主参数满足 $d=O(n)$、$q=O(n^2)$，$J$ 的元素只占 $O(n\log n)$ 位。算法枚举 $k,k_2$ 的元素以及这些小域上的曲线点，扩域 $J$ 用多项式表示。除子权重的存在性证明提到的四次扩域点和抽象对数都不需要作为输入。从 $F$ 到 $J$ 的嵌入可用二元迹分裂求出。矩阵的行列数、每个中间整数的位长和插值次数均为输入长度的多项式。仅这条路线就给出经典算法。

更细的多带位成本存在几条不同路线。

* [基本算法](build/cost.tex)按行更新生成矩阵。若新行把剩余解空间的大小缩小 $k_w$ 倍，所有这类倍数满足 $\sum\log_2 k_w\le c\log_2 L$，其中 $c$ 为列数。按批处理未造成变化的行，并利用这个总量限制真正改变基的成本，得到 $\widetilde O(n^{14})$ 位时间。
* [快速算法](build/fast.tex)加入平移截面产生的整数方阵 $C_0=(q^3+1)I-qA$。它模二等于单位阵，所以行列式为非零奇数，位长为 $\widetilde O(q^2)$。在不同模数分支 $D$ 上若核宽为 $h_D$，则 $\sum h_D\log D\le\log|\det C_0|$。保留各个素因子的支撑即可，缺少的精度可以逐位恢复。配合快速矩阵乘法得到 $n^{10+o(1)}$ 确定性位时间。
* [自适应算法](research/adaptive.md)先对投影列验幂。一次失败至多需要三张网格就能找出一条真约束。共同的对偶方阵限制残差所需的格点。通过对角平移、分块 Krylov 矩阵和亏秩校正，可以在不断增加约束时复用旧逆。把重启、构造、刷新、批量乘法和最后的低秩消元全部计入，得到确定性 $n^{9.6618+o(1)}$ 位时间。[按列分批生成初始矩阵](build/budget.tex)可把工作位降至 $\widetilde O(n^{8.975})$。进一步把像空间和行空间同时压缩，逐轮提取主元，再调整多项式乘法的分组次序，可把[工作位降到 $\widetilde O(n^{8.5})$](build/condense.tex)。[两次压缩](build/projector.tex)只展开最终核基，把工作位进一步降至 $\widetilde O(n^{8.486})$。这里用到矩形矩阵乘法上界。[七个补充模块](../../lean/binary-dlog/extra/README.md)分别检查其中的代数引理和若干费用不等式。
* [随机算法](build/randomized.tex)把大系数写成小整数闭链，对所有行作随机压缩，求解一个奇行列式的有理系统。最后用群幂验证表的全部条目，失败就重试。期望位时间为 $n^{9+o(1)}$。
* [带符号求和的随机算法](build/folding.tex)先在一个小子域上，按随机线性映射的纤维求带符号和。子空间维数的超模性控制压缩后的期望秩损失。把几何条件编码成多项式零点指示函数后，用乘法提升和循环进位，在 $q^{2+o(1)}$ 位时间内对一个输入向量计算整组压缩行。最后逐位求解同一个整数系统两遍。第一遍恢复所需有理坐标的公分母，第二遍消掉分母并读出对数表，最后逐条验幂。总计期望 $n^{8+o(1)}$ 位时间和 $n^{4+o(1)}$ 工作位。这条途径不依赖快速矩阵乘法。
* [节省空间的算法](build/space.tex)逐位求有理解，用未通过的比例检验定位一条能替换的整数行。通过行列式在相关素数上的赋值控制替换总次数，在 $\widetilde O(n^{14})$ 位时间内把工作空间降到 $\widetilde O(n^4)$ 位。再用[混合平面乘法](build/mixed.tex)，相同空间下可达 $n^{66/5+o(1)}$ 位时间。
* [重复查询](build/online.tex)另取 $d=n$ 并平移样本，使它们形成长度 $n$ 的 Frobenius 轨道。每条轨道只需一个标量，总存储 $O(n^2)$ 位。换用小域上的多项式矩阵和循环舍入，可在 $n^{13/4+o(1)}$ 位时间内处理一次查询。制表成本独立计算。[附带生成元的核验](build/certificate.tex)只需 $\widetilde O(n^3)$ 位时间，因为样本范数生成整个目标群。

这些多带指数来自数学分析。Lean 把基本求解过程编成有界树程序，再编译成局部栈操作，最后证明一台有限单带机在固定多项式步数以内写出答案。[独立定量版本](research/explicit_tm.md)进一步证明每个长度 $N$ 的输入最多用 $(N+2)^{2^{2^{1139}}}$ 次单带转移。这项上界保守，不能据此估计实际性能。

## 八　换一种域表示时怎样取坐标

假设拿到的 $g,h$ 只是特征二有限域中的标签。逐次平方，记 $a_i=g^{2^i}$，令 $r$ 为 $a_r=g$ 的最小正下标。这样就找到了 $g$ 所在的最小子域。若 $h^{2^r}=h$，取 $u=h$。否则取 $u=1$，只保留主算法算出的阶 $e$ 并给出无解报告。因为 $e\mid 2^r-1$，后一种情况必有 $h^e\ne1$。

取 $P(T)=\prod_{i<r}(T+a_i)$。这是 $g$ 的最小多项式。令 $c=u/P'(g)$，用拉格朗日插值写出
$$
         U(T)=\sum_{i<r}c^{2^i}\prod_{j<r,\ j\ne i}(T+a_j).
$$
把系数平方一次只会循环置换各项，所以 $P,U$ 的系数都在 $\mathbb F_2$。代入 $g$ 后只有第零项留下，值为 $u$。逆元可用 $2^r-2$ 次幂得到。取 $g+g$ 和 $g^{2^r-1}$ 得零和一，用相等测试读出每个系数。这样就得到了一次标准输入。

[形式化和计数](../../lean/binary-dlog/oracle/README.md)证明最多使用 $3r^2+17r$ 次域加法、乘法和相等测试。平衡乘积树把查询数降到 $\widetilde O(r)$。若标签只能用相等测试区分，固定 $\mathbb F_{2^r}$ 上一个生成元且 $r\ge3$，则某个目标至少需要 $2r-1$ 次乘积与相等测试。该下界假设确定性，并允许免费的仿射组合。[论文证明](build/opaque.tex)同时交代了加强模型的精确界。

## 九　建议的独立审读顺序

1. 可从[只使用 Lean 基础库的逐位定义](../../lean/binary-dlog/bare/BitDLPStatement.lean)开始，再检查 [Mathlib 版](../../lean/binary-dlog/formal/BinaryPT/PublicStatement.lean)的量词顺序、输入长度、不可约条件、阶、最小性和拒绝码。再看[抽象域推论](../../lean/binary-dlog/checks/AbstractField.lean)中的 `AbstractPolynomialTime`。同一台机器先于所有域固定，每个域的坐标又先于该域中的所有输入对固定。
2. 对照[正确性入口](../../lean/binary-dlog/formal/BinaryCM/Main.lean)、[制表](../../lean/binary-dlog/formal/BinarySecant/Engine.lean)、[比较定理](../../lean/binary-dlog/formal/BinarySecant/Comparison.lean)、[公共指数](../../lean/binary-dlog/formal/BinaryTwo/FastDirect.lean)和[单带编译](../../lean/binary-dlog/formal/BinaryPT/Algorithm.lean)。特别检查曲线存在性、扩域的表示方式及网格投影。
3. 依照[核验说明](../../lean/binary-dlog/checks/README.md)从源程序重新编译，或者直接用另一内核核验压缩证明。摘要一致性检查、声明依赖检查和证明类型检查分别回答不同问题。
4. 数值方面，先对[固定答案](../../experiments/binary-dlog/tests/check_published.py)验证幂等式。再看[40 次实例](build/finite40.tex)和[128、256 次配对实例](build/paired.tex)，分清对有限个输入的核验、固定取样集上的全指数证明和一般参数的复杂度定理。

5. 若要审查更小的时间指数，按[位成本复核](research/adaptive.md)检查不同分支的总权重、退化时的广义逆和最终指数平衡。另可读[奇异网格](build/stationary.tex)，其中有随意选取原像产生错误比例的具体例子。

当前版本尚未经过外部同行评审。若只关心统一多项式时间结论，前六节给出的算法、原始的多项式成本估计和单带形式化已经足够。
