# 256 位配对幂译码

[paired256.cpp](paired256.cpp) 从配对幂表恢复 $t$ 和任意非零公共乘子 $\lambda$。所有 $0\le t\le 2^{128}$ 都适用，包括 $0$、最大值和不与群阶互素的标量。算法最多做两次插值，每次只要求一个非零解，不假定抽取的方程组满秩。

## 复现

编译需要支持 `__uint128_t` 的 C++17 编译器和 Boost.Multiprecision 头文件。与表生成器共用的 [field256.hpp](field256.hpp) 实现 256 位二进制域运算。以下命令使用单线程。

```sh
g++ -std=c++17 -O3 -march=native tests/paired256.cpp -o /tmp/paired256
/tmp/paired256 --selftest
/tmp/paired256 < table.hex
```

在支持 PCLMUL 的 x86 机器上也可以用 `-mpclmul` 代替 `-march=native`。编译器启用 VPCLMULQDQ 和 AVX512BW 时，128 位子域中的向量更新每次处理四个元素。省去加速选项可用逐位乘法。

令 $q=256$，$k=\mathbb F_q$，$K=\mathbb F_{q^2}$，$F=\mathbb F_{q^{32}}$，$J=\mathbb F_{q^{16}}\subset F$。基于多项式的二进制编码均以最低位表示常数项。

| 参数 | 数值 |
|---|---|
| $k,K$ 的模多项式编码 | $283,65581$ |
| $F$ 的模多项式 | $X^{256}+X^{10}+X^5+X^2+1$ |
| $k$ 中 $X$ 的剩余类在 $K$ 中的编码 | $16493$ |
| $K$ 中 $X$ 的剩余类在 $F$ 中的编码 | `212a7c5c74262937ec54475141cccca0e9c6cd40f44e828de69feb653a4d2e5c` |
| 默认 $\alpha$ 在 $F$ 中的编码 | `3d9b94d975e657f68e9f0108af48ddf251f38dbece4cb6a565261f24ceb56707` |
| $a=\alpha^{q^{16}+1}$ 和 $x=\sqrt a$ 在 $K$ 中的编码 | $15374,37061$ |

输入有 65536 行，按 $z\in K$ 的编码 $0,\ldots,65535$ 递增排列，每行是高位在前的 64 个十六进制数字。零表示缺样本。所有非零样本须满足
$$
 R(z)=\lambda B_z^{S_0t},\qquad B_z=(\alpha+z)(\alpha+z^q),\qquad
 S_0=2^{128}-1,\quad L=2^{128}+1,\quad N=S_0L=2^{256}-1 .
$$
必须给定 $0,x$ 及全部
$$
 \Omega=\{z\in K^\times:\operatorname{Tr}_{K/\mathbb F_2}(z+a/z)=1\}.
$$
默认参数下 $|\Omega|=32992$，共需 32994 个已知点。其余样本可给可不给。程序只在重新计算并核对全部非零样本后向标准输出写一行，格式为十进制 $t$、空格、64 位十六进制 $\lambda$。失败时退出码非零，诊断信息写入标准错误。`--alpha HEX` 可替换公开参数 $\alpha$，程序会重算并检查 $a,x$ 和整个取样集。

## 阶证书与唯一性

记
$$
 p=59649589127497217,\qquad r=5704689200685129054721.
$$
程序检查 $L=pr$、$\alpha^{q^{16}}\ne\alpha$、$a\in k^\times$ 和
$$
 g=\alpha^{S_0},\qquad g^L=1,\quad g^p\ne1,\quad g^r\ne1 .
$$
自测通过以下分解和见证元证明 $p,r$ 为不同素数。

| $n$ | $n-1$ | 见证元 |
|---|---|---|
| $p$ | $2^9\cdot116503103764643$ | $3$ |
| $r$ | $2^9\cdot3^5\cdot5\cdot12497\cdot733803839347$ | $21$ |

表中所有因子均试除验证。对见证元 $b$ 检查 $b^{n-1}\equiv1\bmod n$，且每个素因子 $\ell\mid n-1$ 都满足 $b^{(n-1)/\ell}\not\equiv1\bmod n$。因此 $b$ 的阶为 $n-1$，迫使 $n$ 为素数。故 $g$ 的阶恰为 $L$。

令 $e=S_0t$。由 $(\alpha+x)^2/\alpha=\alpha+\alpha^{q^{16}}\in J^\times$，可得
$$
 R(0)=\lambda\alpha^{2e},\qquad R(x)=\lambda\alpha^e,\qquad
 \lambda=\frac{R(x)^2}{R(0)},\qquad \frac{R(0)}{R(x)}=g^t .
$$
最后的比值保证 $t$ 在规定范围内唯一。若该比值为一，则 $t=0$，复核常数表即可。以下设 $0<e<N$。

## 从配对幂得到一次插值

写 $e=\sum_{i=0}^{31}e_i q^i$，$0\le e_i<q$。因为 $S_0=q^{16}-1$ 整除 $e$，故 $q^{16}e\equiv-e\bmod N$。乘以 $q^{16}$ 循环交换两半数位，而 $N-e$ 逐位取补，因此
$$
 e_i+e_{i+16}=255\quad(0\le i<16),\qquad s=\sum_i e_i=4080 .
$$
置 $\alpha_i=\alpha^{q^i}$，$f_i(T)=T+\alpha_i$，$f=\prod_i f_i$，$H=\prod_i f_i^{e_i}$。由于 $z^{q^2}=z$，两个因子在取 $q^i$ 次幂时至多交换次序，有
$$
 B_z^e=H(z)H(z^q),\qquad H(x)^2=H(0)=\alpha^e.
$$

定义
$$
 b_i=\frac{x}{x+\alpha_i},\qquad M(V)=\prod_i(V+b_i),\qquad
 P(V)=V^sH(x+x/V)=H(x)\prod_i(V+b_i)^{e_i}.
$$
由 $\alpha_{i+16}=a/\alpha_i$ 得 $b_{i+16}=b_i+1$，故 $M\in k[V]$，$M(V+1)=M(V)$，$P(V)P(V+1)=H(0)M(V)^{q-1}$。

令 $\sigma v=v^q+1$。对 $v\in K^\times$ 取 $z=x+x/v^q$，正好遍历有限点 $z\ne x$。对 $v=0$ 取 $z=\infty$，令 $R(\infty)=\lambda$，$B_\infty=1$。因 $q-1\mid s$ 且 $v^{q+1}\in k^\times$，在非零 $v$ 处有 $R(z)=\lambda P(v)P(v^q)$。代入上面的乘积公式得到
$$
 P(v)=c_v P(\sigma v),\qquad
 c_v=\frac{R(z)}{R(x)}M(v)^{q-1}. \tag{1}
$$
这里使用 $M(v^q)^{1-q}=M(v)^{q-1}$。$P(0)=x^s=1$，$P(1)=H(0)$，故 (1) 对 $v=0$ 同样成立。

### 把系数降到 128 位子域

令 $u=b_0$。$q^{16}$ 次幂把 $u$ 和每个 $b_i$ 都加一，所以 $u\notin J$ 而 $u+b_i\in J$。特别地
$$
 \frac{P(X+u)}{H(x)}=\prod_i(X+u+b_i)^{e_i}\in J[X].
$$
在所有已知点上求一个非零的 $U\in J[X]$，满足
$$
 \deg U\le4080,\qquad U(v+u)=c_v U(\sigma v+u). \tag{2}
$$
上式中的首一多项式保证解存在。因为 $F=J+Ju$，每个等式拆成至多两个 $J$ 线性方程。只须 4081 个子域未知量。程序取 $\eta\in F$ 的编码为 `85f1fa48a64056aace2d270004fea1142737bcf592f3634aed01859e7bcff6bb`，验证 $\eta^{128}+\eta^7+\eta^2+\eta+1=0$，并对 $\eta^j,u\eta^j$（$0\le j<128$）做二进制消元以验证其构成基并计算坐标。子域乘法据此按模 $T^{128}+T^7+T^2+T+1$ 进行。整域元素写成 $d_0+d_1u$ 时使用 $u^2=u+\kappa$，$\kappa=u^2+u\in J$。

## 任意非零解的重数界

令 $\widetilde U(V)=U(V+u)$。对 (2) 的任意非零解置
$$
 D(T)=\left(\frac{T+x}{x}\right)^s \widetilde U\left(\frac{x}{T+x}\right),\qquad
 A(T)=\frac{T^sD(a/T)}{R(x)} .
$$
二者是次数至多 $s$ 的非零多项式。在 $z\in\Omega$ 处，$z^q$ 和 $a/z$ 在坐标 $x/(T+x)$ 下分别对应 $v$ 和 $\sigma v$。由于 $P$ 在 $K$ 上无零点，用 (2) 除以 (1) 可知
$$
 \frac{D(z^q)}{H(z^q)}=\frac{D(a/z)}{H(a/z)} .
$$
由 $T^sH(a/T)=H(0)f(T)^{q-1}/H(T)$ 得
$$
 D(z^q)=R(z)f(z)^{1-q}A(z).
$$

构造
$$
 W=D f^{q+1}/H,\qquad G=\lambda A H f^2.
$$
二者是次数至多 $32(q+1)=8224$ 的多项式。因 $1-q+q(q+1)=q^2+1$ 且 $f(z)\in K^\times$，有 $W(z^q)=G(z)$。$\Omega$ 在 $q$ 次幂下不变，故也有 $W(z)=G(z^q)$。对两个方向分别应用[论文中配对样本的重数界](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/paired.tex)，取其中 $s_{\rm lemma}=256,m=32,c=a,\eta_{\rm lemma}=0$。这里 $256\ge4m+4$，各 $\alpha_i$ 均在 $K$ 外。故 $W,G$ 在各 $\alpha_i$ 处的重数模 $256$ 的最小非负余数都至多 $2m+2=66$。尤其
$$
 d_i=\operatorname{ord}_{u+b_i}U=\operatorname{ord}_{\alpha_i}D,\qquad
 0\le [d_i+1-e_i]_{256}\le66 . \tag{3}
$$

## 第二次插值只需 1105 个子域系数

若 $d_i$ 已逐对互补，先尝试由它们组成指数，要求能被 $S_0$ 整除并通过原表复验。否则令
$$
 h_i=[160-d_i]_{256},\qquad h_{i+16}=255-h_i\quad(0\le i<16),
 \qquad h=\sum_i h_i q^i .
$$
同样有 $S_0\mid h$。根据 (3)，前十六位满足 $[e_i+h_i]_{256}\in[95,161]$，故 $e+h\ne N$。模 $N$ 的加法把最高位进位送回最低位，各处进位都是零或一。于是 $e'=[e+h]_N$ 非零且仍具有互补数位，并且
$$
 95\le e'_i\le162,\qquad 93\le e'_{i+16}\le160 \qquad(0\le i<16).
$$

对 $R'(z)=R(z)B_z^h$ 考虑相同的系统。下文 $W,G,D,A,H$ 都表示第二轮对象。由 $\operatorname{ord}_{\alpha_i}W\ge257-e'_i\ge95$、$\operatorname{ord}_{\alpha_i}G\ge e'_i+2\ge95$ 和余数上界 $66$ 可知 $f^q$ 同时整除 $W,G$。写 $W=f^q C$，$G=f^q E$，则 $\deg C,\deg E\le32$。在 $\Omega$ 上
$$
 f(z)C(z^q)=f(z)^q E(z).
$$
程序检查 $|\Omega|>8224$，两边次数均不超过 $8224$，所以是多项式恒等式。由 $f^{q-1}\mid C(T^q)$ 知 $C$ 在所有 $\alpha_{i+1}$ 处为零，因此是 $f$ 的非零常数倍。这说明 $D$ 是 $H$ 的常数倍，任意非零解都给出准确的 $e'_i$。

实现时还可预除确定的因子。第二轮真解至少含有 $M(X+u)^{93}$，且该多项式在 $J[X]$ 中。令 $U(X)=M(X+u)^{93}U_0(X)$，则对 $U_0$ 只需求
$$
 \deg U_0\le4080-32\cdot93=1104,\qquad
 U_0(v+u)= c_v (B_z/B_x)^h M(v)^{93(q-1)} U_0(\sigma v+u).
$$
这是因为 $M(\sigma v)=M(v)^q$。每个非零解乘回已知因子都满足第二轮完整系统。对 $U_0$ 读出的各重数加 $93$ 即得 $e'_i$。最后按 $e=[e'-h]_N$ 恢复并精确计算 $t=e/S_0$。幂表的指数和标量使用 256 位无符号整数，避免将最大标量 $2^{128}$ 截成零。

## 分组插值与自适应补行

取 $k$ 中二进制编码 $1,12,18,32,66,130$ 张成的六维 $\mathbb F_2$ 子空间 $S$，令 $p_S(X)=\prod_{b\in S}(X+b)$。由递推 $p_{S+\mathbb F_2 b}=p_S^2+p_S(b)p_S$（$b\notin S$）可知 $p_S$ 为加法多项式。$1\in S$ 保证 $p_S(u)\in J$。因此
$$
 Y=p_S(v+u)=p_S(v)+p_S(u)\in J,\qquad
 p_S(v+u)=p_S(\sigma v+u)\iff v+v^q+1\in S .
$$
同一纤维内的点相差 $S$ 中的元素，在 $\sigma$ 下仍相差同一元素。对于正确的表，$v\mapsto\sigma v$ 和 $v\mapsto v+1$ 分别给出 (2) 的反向方程和 $q^{16}$ 次幂共轭方程。具体地，逆向方程由 $c_{\sigma v}=1/c_v$ 给出，而对 (2) 取 $q^{16}$ 次幂把 $u$ 送到 $u+1$，保持 $v,\sigma v$ 及 $U$ 的系数不变，故 $c_{v+1}=c_v^{q^{16}}$。每个轨道只取一个已知代表。默认的 $\Omega$ 有 8416 个点满足分组条件。这里 $v\mapsto v+1$ 对应 $z\mapsto a/z$，而 $v\mapsto\sigma v$ 对应 $z\mapsto a/z^q$。它们及其复合均保持 $\Omega$。非平凡固定点须满足 $z\in k$ 或 $z^{q+1}=a$，都会使 $z+a/z$ 落在 $k$ 中，因而不在 $\Omega$ 内。这给出 2104 个四元轨道，另有 $v=0,1$ 的二元轨道。它们最多提交 4210 个子域标量方程，实际秩依输入而变。

令 $Y=p_S(X)$，把解写成 $\sum_{j=0}^{63} X^j U_j(Y)$。在满足分组条件的点上，每个标量方程都是对同一纤维处 64 个数值 $U_j(Y)$ 的线性约束。先不限制次数，已加入分组约束的解构成 $J[Y]$ 子模。从模基 $1,X,\ldots,X^{63}$ 开始，记新行在各基向量 $b_i$ 上的值为 $\delta_i$。若不全为零，选 $\delta_i\ne0$ 且次数最小的 $b_i$。给其余向量 $b_j$ 加上 $(\delta_j/\delta_i)b_i$ 消去该行，再把 $b_i$ 改为 $(Y+y)b_i$，其中 $y$ 是该纤维的值。消去后新条件仅要求第 $i$ 个系数在 $y$ 处为零，因而这给出下一组模基。

基向量次数模 $64$ 互异，乘非零 $J[Y]$ 系数后最高项不会抵消。于是次数超过上限的向量可以删去，而次数不超上限的所有 $Y^j b_i$ 构成当前有限维核的 $J$ 基。再取一个非零候选，若任一已知点失败，将失败的标量方程投影到当前核上做增量消元。这必使维数下降。真解始终保留，故第一轮至多加入 4080 条独立约束，第二轮至多加入 1104 条。完整验算保证了提前终止的正确性。读重数用特征二的 Taylor 平移，按 $(X+b)^{2^j}=X^{2^j}+b^{2^j}$ 逐层处理。

主插值保存 64 个各有 4096 个子域元素的向量，约 4 MiB。补行时只对剩余核消元，最坏的主元存储量为 $4081^2$ 个子域元素，约 254 MiB。给出的自测在单线程下实测峰值约为 30 MiB。

## 自测范围

`--selftest` 在 256 位域中逐一核对二进制基的乘法和平方，并用 $X^{2^{256}}=X$ 及 $X^{2^{128}}+X$ 在商环中可逆来验证模多项式不可约。还检查 128 位子域的乘法、二次扩张坐标、全部 $K$ 元素的嵌入、逐点迹条件和两个素因子的证书。

测试直接由 $B_z^{S_0t}$ 生成输入，依次覆盖一般标量、零、$1,L-1,\lfloor L/2\rfloor,p,r$，改变乘子并测试缺样本和完整表。三种损坏例分别删去一个必需点、改动单点、同时改动一个四元轨道。最后一例仍满足范数及两种对合的初步检查，译码器必须拒绝。默认模式不读取标量或任何对数表。
