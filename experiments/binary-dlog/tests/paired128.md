# 128 位配对幂的确定性译码

[paired128.cpp](paired128.cpp) 的输入只有幂表和公开参数。对下述有限参数，只要已知点包含 $\Omega\cup\{0,x\}$，对每个 $0\le t<L$ 和每个非零乘子 $\lambda$ 都能恢复 $(t,\lambda)$。算法至多进行两次插值，每次只需一个非零解。无需猜测采样矩阵的秩。

## 接口及复核

从项目根目录运行

```sh
g++ -O3 -std=c++17 -march=native tests/paired128.cpp -o /tmp/paired128
/tmp/paired128 --selftest
/tmp/paired128 < table.hex
```

程序使用单线程。在支持 PCLMUL 的 x86 处理器上也可把 `-march=native` 换成 `-mpclmul`。两者都省去时可用逐位乘法。向量路径在编译器启用 VPCLMULQDQ 和 AVX512BW 时同时处理四个域元素。自测按二进制基向量逐对比较无进位乘法和逐位乘法，并检查向量更新。

记 $q=256$，$k=\mathbb F_q$，$K=\mathbb F_{q^2}$，$F=\mathbb F_{2^{128}}$。三个二进制模数依次是 $283,65581,2^{128}+135$，低位表示常数项。$k$ 的多项式基变量 $t$ 在 $K$ 中的编码为 $16493$，$K$ 的多项式基变量 $W$ 在 $F$ 中的编码为 `5de72d989819fdbd73b5e20fc14e6bca`。默认 $\alpha$ 的编码为 `638d0e9e95b5bfae37ebeb55ac13fe7b`。可用 `--alpha HEX` 指定满足下述条件的其他 $\alpha$。

取
$$
 N=q^{16}-1,\qquad L=67280421310721,\qquad S_0=N/L,\qquad
 a=\alpha^{q^8+1}\in k^\times,\qquad x=\sqrt a.
$$
要求 $\alpha$ 在 $k$ 上的次数为 $16$，且 $\alpha^{S_0}\ne1$。程序检查这些条件。自测对 $L$ 试除至平方根，验证其素性。默认参数下 $a=\sqrt 2$，$x$ 在 $K$ 中的编码为 $789$。这里的 $2$ 是 变量 $t$ 在 $k$ 中的编码。$t$ 的乘法阶是 51。

标准输入按 $z\in K$ 的编码 $0,1,\ldots,65535$ 给出 65536 行。每行恰为 32 个十六进制数字，高位在前，零表示该样本缺失。非零样本满足
$$
 R(z)=\lambda B_z^{S_0t},\qquad B_z=(\alpha+z)(\alpha+z^q),\qquad
 \lambda\in F^\times .
$$
需要的点集为
$$
 \Omega=\{z\in K^\times:\operatorname{Tr}_{K/\mathbb F_2}(z+a/z)=1\}
$$
以及 $0,x$。默认参数下 $|\Omega|=32656$，两个特殊点均在 $\Omega$ 外。对其他允许的 $\alpha$，也总有 $|\Omega|>4112$。事实上，光滑三次曲线 $Y^2+ZY=Z^3+aZ$ 在 $K$ 上有 $2q^2-2|\Omega|$ 个点。非零 $Z$ 处将方程除以 $Z^2$，可知每个非零 $Z\notin\Omega$ 给出两个点，其余点为原点和无穷远点。由 Hasse 界得 $|\Omega|\ge(q^2-1-2q)/2$。

程序接受额外样本，也会尝试更稀的表。下面的必成功证明适用于全部规定点均在的情形。程序仅在逐一核对每个非零样本后才输出，标准输出只有十进制 $t$、空格和 32 位十六进制 $\lambda$。诊断信息写入标准错误。

## 从两个特殊点得到乘子

令 $e=S_0 t$。由 $q^8+1=274177 L$ 得 $q^8-1\mid e$。又因 $(\alpha+x)^2/\alpha=\alpha+\alpha^{q^8}$ 属于 $\mathbb F_{q^8}^\times$，有
$$
 R(0)=\lambda\alpha^{2e},\qquad R(x)=\lambda\alpha^e,\qquad
 \lambda=R(x)^2/R(0).
$$
比值 $R(0)/R(x)=(\alpha^{S_0})^t$ 唯一确定 $t$，因为底数的阶恰为素数 $L$。比值为 $1$ 时直接复核常数表。以下设 $t\ne0$。

更一般地，以下插值对 $(0,N)$ 中任何 $q^8-1$ 的倍数 $e$ 都成立。写 $e=\sum_{i=0}^{15}e_i q^i$，其中 $0\le e_i\le255$。乘 $q^8$ 模 $N$ 轮换八个数位，而 $q^8 e\equiv-e\bmod N$。因此
$$
 e_i+e_{i+8}=255\quad(0\le i<8),\qquad s=\sum_i e_i=2040.
$$
取 $\alpha_i=\alpha^{q^i}$，$f_i(T)=T+\alpha_i$，$f=\prod_i f_i$，$H=\prod_i f_i^{e_i}$。由于 $z^{q^2}=z$，对 $B_z$ 逐位取幂时两因子至多交换次序，故
$$
 B_z^e=H(z)H(z^q),\qquad H(0)=\alpha^e=H(x)^2.
$$

## 用倒数对合把 4082 个未知量化成 2041 个

置
$$
 r_i=\frac{x}{x+\alpha_i},\qquad
 M(V)=\prod_i(V+r_i),\qquad
 P(V)=V^s H(x+x/V)=H(x)\prod_i(V+r_i)^{e_i}.
$$
因 $\alpha_{i+8}=a/\alpha_i$，有 $r_{i+8}=r_i+1$。从而 $M\in k[V]$，$M(V+1)=M(V)$，且
$$
 P(V)P(V+1)=H(0)M(V)^{q-1}.
$$

对 $v\in K^\times$ 置 $z=x+x/v^q$，$\sigma v=v^q+1$。这遍历了 $z\ne x$ 的所有有限点。$v^{q+1}\in k^\times$ 且 $q-1\mid s$，因此 $R(z)=\lambda P(v)P(v^q)$。令 $v=0$ 对应 $z=\infty$，并取 $R(\infty)=\lambda$。由 $P(0)=x^s=1$，$P(1)=H(0)$ 知下式在 $v=0$ 也成立。
$$
 P(v)=c_v P(\sigma v),\qquad
 c_v=\frac{R(z)}{R(x)} M(v)^{q-1}. \tag{1}
$$
实际计算只依赖右侧的已知量。这里使用 $M(v^q)^{1-q}=M(v)^{q-1}$。在所有有样本的行上求任意非零多项式 $U$ 满足 (1)，次数至多 $s$。$P$ 的存在保证核非零。

对这样一个 $U$ 置
$$
 D(T)=\left(\frac{T+x}{x}\right)^s U\left(\frac{x}{T+x}\right),
 \qquad A(T)=\frac{T^s D(a/T)}{R(x)} .
$$
二者均为次数至多 $s$ 的非零多项式。对 $z\in\Omega$，坐标变换将 $z^q,a/z$ 分别送到 $v,\sigma v$。将 $U$ 与 $P$ 的 (1) 相除可得
$$
 \frac{D(z^q)}{H(z^q)}=\frac{D(a/z)}{H(a/z)} .
$$
利用 $T^sH(a/T)=H(0) f(T)^{q-1}/H(T)$ 和 $R(x)=\lambda H(0)$，化为
$$
 D(z^q)=R(z) f(z)^{1-q} A(z). \tag{2}
$$
重数 $d_i=\operatorname{ord}_{\alpha_i}D=\operatorname{ord}_{r_i}U$ 可直接在变换后读取。

## 重数界和定心

定义
$$
 W=D f^{q+1}/H,\qquad G=\lambda A H f^2 .
$$
二者都是次数至多 $16(q+1)=4112$ 的多项式。在 $\Omega$ 上，(2) 给出
$$
 W(z^q)=\lambda A(z) H(z) f(z)^{1-q+q(q+1)}=G(z).
$$
这里 $1-q+q(q+1)=q^2+1$，而 $f(z)\in K^\times$。两侧若少乘一个 $f$，这一步一般不成立。

$\Omega$ 在 $q$ 次幂下不变，所以也有 $W(z)=G(z^q)$。对这两个方向应用[论文中配对样本的重数界](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/paired.tex)，其参数取 $s_{\rm lemma}=256$，$m=16$，$c=a$，$\eta=0$。次数界为 $16(256+1)$，$256\ge4\cdot16+4$，各 $\alpha_i$ 均不在 $K$ 中。故 $W,G$ 在每个 $\alpha_i$ 的重数模 $256$ 的最小非负余数均至多 $34$。特别地
$$
 0\le [d_i+1-e_i]_{256}\le34. \tag{3}
$$

若读出的 $d_i$ 逐对互补，先试用它们组成指数，要求该指数能被 $S_0$ 整除并核验原表。未通过时取
$$
 h_i=[128-d_i]_{256},\qquad h_{i+8}=255-h_i\quad(0\le i<8),
 \qquad h=\sum_i h_i q^i.
$$
同样有 $q^8-1\mid h$。由 (3)，前八个 $[e_i+h_i]_{256}$ 都在 $[95,129]$。不可能有 $e+h=N$，否则对应数位互补而和为 $255$。所以 $e'=[e+h]_N$ 非零且仍有互补数位。模 $N$ 加法等于把最高位的进位送回最低位，各处进位属于 $\{0,1\}$。因此前八位 $e'_i$ 在 $[95,130]$，后八位在 $[125,160]$。

第二轮对 $R'(z)=R(z)B_z^h$ 求解，代码直接将 $c_v$ 乘以 $(B_z/B_x)^h$，约定 $B_\infty=1$。以下 $H,D,A,W,G$ 都表示第二轮对象。现在每个 $\alpha_i$ 处
$$
 \operatorname{ord}W\ge257-e'_i\ge97,\qquad
 \operatorname{ord}G\ge e'_i+2\ge97 .
$$
二者均大于余数上界 $34$，故 $f^q$ 同时整除 $W,G$。写成 $W=f^q J$、$G=f^q C$，有 $\deg J,\deg C\le16$。在 $\Omega$ 上得到
$$
 f(z)J(z^q)=f(z)^q C(z).
$$
两边次数至多 $4112$，小于 $|\Omega|$，因而是多项式恒等式。于是 $f^{q-1}\mid J(T^q)$，$J$ 在所有 $\alpha_{i+1}$ 处为零。$J$ 非零且次数至多 $16$，只能是 $f$ 的非零常数倍。由 $W=D f^{q+1}/H$ 知 $D$ 是 $H$ 的常数倍。第二次插值得到的任意非零解都精确给出 $e'_i$，最后算 $e=[e'-h]_N$ 并除以 $S_0$。

## 分组插值与补行

取 $k$ 中二进制编码 $140,3,6,12,24$ 的 $\mathbb F_2$ 线性张成空间 $S$，置
$$
 p(X)=\prod_{b\in S}(X+b).
$$
程序从 $p_0=X$ 出发，每加一个基向量 $b$ 便令 $p_{j+1}=p_j^2+p_j(b)p_j$。这也证明 $p$ 是次数 $32$ 的首一加法多项式。分组条件为
$$
 p(v)=p(\sigma v)\quad\Longleftrightarrow\quad v+v^q+1\in S.
$$
在默认的 $\Omega$ 中有 4200 个这样的点。因 $\sigma$ 在原坐标上对应 $z\mapsto a/z^q$，所以它保持 $\Omega$。固定点满足 $z^{q+1}=a$，此时 $z+a/z=z+z^q\in k$ 的绝对迹为零，故 $\Omega$ 内无固定点。每个二元轨道只需取一行，共 2100 行。选择这个 $S$ 是为了得到足够多的分组方程，证明不依赖它们线性无关。

令 $Y=p(X)$。多项式 $X^rY^j$ 的次数为 $32j+r$，$0\le r<32$，给出了按次数排列的首一基。把 $U$ 写成 $\sum_{r=0}^{31} X^r U_r(Y)$。若 $p(v)=p(\sigma v)=y$，一行约束就是
$$
 \sum_{r=0}^{31}\big(v^r+c_v(\sigma v)^r\big)U_r(y)=0.
$$
这类约束的解构成 $F[Y]$ 子模。从 $1,X,\ldots,X^{31}$ 的模基开始，每步计算新行在各基向量上的值 $\delta_j$。若不全为零，取值非零且次数最小的基向量 $b_i$，将其他 $b_j$ 改为 $b_j+(\delta_j/\delta_i)b_i$，再将 $b_i$ 改为 $(Y+y)b_i$。先消去其余列后，新约束恰要求第 $i$ 个系数在 $y$ 处为零，故更新后的向量仍是解模的一组基。

各基向量的次数模 $32$ 始终互异，更新中只有主元的次数增加 $32$。不同基向量乘以非零 $F[Y]$ 系数后最高项不可能抵消。因此丢弃次数超过 $2040$ 的向量是安全的，而留下的 $Y^j b_i$ 中次数至多 $2040$ 的所有项恰为当前有限维核的 $F$ 基。每个非平凡约束将其维数减一。这里的分组确实覆盖整条纤维，因为同一纤维内相差 $b\in S\subset k$ 的两点在 $\sigma$ 下仍相差 $b$。

随后试一个非零核向量。若任一已知行失败，就把该行投影到这个核上做增量消元。失败保证投影后的约束严格降维。整个过程至多增加 2040 条独立约束。所有给定行通过后再读重数。求值按 $p$ 的纤维共享 $U_r(y)$，重数由 $U(X+r_i)$ 的首个非零系数确定，平移利用特征二恒等式 $(X+r_i)^{2^j}=X^{2^j}+r_i^{2^j}$。

主插值仅保存 32 个长度 2048 的系数向量。补行时最坏需要 $2041^2$ 个域元素的主元空间，约 64 MiB。默认自测在单线程下峰值约 14 MiB，涵盖零指数、$1,L-1,\lfloor L/2\rfloor$ 及三个其他标量、不同乘子、缺失样本和完整表，并检查损坏表被拒绝。自测生成幂表时直接计算 $B_z^{S_0t}$，译码入口只接收公开参数和表。
