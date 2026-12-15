# 固定节点成对求积的局部下界

[整数球附录](../paper/balls.tex) 和 [剩余类附录](../paper/residue.tex) 都把若干窗口配成对，每对使用一个 Plackett 积分变量。这里考察给定一套节点和权重、对窗口参数作统一逐点逼近的模型。证明只涉及实解析和有限矩阵的秩。

在 $d=\Theta(\sqrt{n/\log_2 n})$、目标绝对误差 $2^{-n}$ 时，固定配对的通用规则至少需要 $n^{(1/4-o(1))d}$ 个多维节点。这个指数与两附录中**固定一组尺度后的求积因子**相符。第 5 节把结论从实参数推广到半整数网格。第 6 节另给保留原有系数、只删减尺度组时的限制。

本笔记没有给出一般高斯和算法的时间下界。它也没有给出离散对数问题的复杂度下界。使用目标格、相位或实际参数自适应选点的算法，以及直接在求和后估计误差的方法，均可能超出以下模型。第 7 节列出具体限制。

## 1. 窗口及固定节点模型

写 $\mathrm e(t)=\exp(2\pi\mathrm i t)$，并定义

$$
F(x)=\int_0^x e^{-\pi y^2}\,dy,\qquad
w(x)=F(x)-F(x/2).
$$

这是 [成对求积笔记](paired-signs.md) 的细尺度窗口。对 [带径向阻尼的锥形和](damped-cone.md)，取 $v=0$ 时也有
$e^{-2\pi uv}(F(u-v)-F(u/2-2v))=w(u)$。
这个特例属于整数球附录所陈述的通用仿射窗口引理。该附录具体使用的半整数平移会使 $v$ 非零，因此不能仅用此特例对它的全部实际调用作下界推论。

设 $d=2r$，$r\ge1$。将 $2r$ 个实参数按固定顺序配对。记公共阻尼为 $0\le\epsilon\le5$，这个范围包括正文求积用的 $4+j/(64l_0)$。单对的目标是

$$
H_\epsilon(x,y)=e^{-\pi\epsilon(x^2+y^2)}w(x)w(y).
$$

对 $0\le t\le1$ 置

$$
A(t)=\frac{2t}{1+t^2},\quad B(t)=\frac{1-t^2}{1+t^2},\quad
K(t,u,v)=e^{-\pi A(t)^2(u^2+v^2)}
            \frac{\sin(2\pi A(t)B(t)uv)}{2\pi t}.
$$

在零处取连续延拓 $K(0,u,v)=2uv$。令 $\eta_1=1$、$\eta_{1/2}=-1$，记带阻尼的四角组合为

$$
P_\epsilon(t;x,y)=e^{-\pi\epsilon(x^2+y^2)}
\sum_{\alpha,\beta\in\{1,1/2\}}\eta_\alpha\eta_\beta K(t,\alpha x,\beta y).
$$

由 Plackett 恒等式，$\int_0^1P_\epsilon(t;x,y)\,dt=H_\epsilon(x,y)$。

**固定节点规则。** 允许使用以下形式的任意复线性组合

$$
\mathcal A(\boldsymbol x,\boldsymbol y)
 =\sum_{a=1}^{M}c_a\prod_{i=1}^r
    P_{\epsilon_{a,i}}(t_{a,i};x_i,y_i),
\qquad 0\le t_{a,i}\le1,\quad 0\le\epsilon_{a,i}\le5. \tag{1}
$$

其中 $M$ 计的是多维节点数。各 $t_{a,i},\epsilon_{a,i},c_a$ 可依赖于 $n,r$ 和目标阻尼 $\epsilon$，但在改变 $(\boldsymbol x,\boldsymbol y)$ 时保持不变。节点间可以相关，无须是张量网格，权重可以有任意符号。允许节点带各自的阻尼，使这个模型也包含把多个实阻尼节点线性合并的做法。普通的固定阻尼求积取 $\epsilon_{a,i}=\epsilon$ 即可。

我们甚至只在对角参数 $x_i=y_i$ 上比较 $\mathcal A$ 与

$$
\mathcal H_\epsilon(\boldsymbol x,\boldsymbol y)
  =\prod_{i=1}^r H_\epsilon(x_i,y_i).
$$

**命题 1。** 设 $n\ge256r$，$k=\lfloor n/(256r)\rfloor$。若在全部

$$
x_i=y_i=\sqrt{j_i},\qquad j_i\in\{0,\ldots,2k-1\}
$$

处有 $|\mathcal A-\mathcal H_\epsilon|\le2^{-3n/4}$，则

$$
 M\ \ge\ (k/8)^r . \tag{2}
$$

实参数的这个结论不要求任何权重范数界。若 $d=2r=\Theta(\sqrt{n/\log_2 n})$，则

$$
\log_2 M\ge
\frac d2\big(\log_2(n/d)-O(1)\big)
=\left(\frac14+o(1)\right)d\log_2 n . \tag{3}
$$

对奇数个窗口的通用问题，可用一个固定的非零窗口与一个补齐的常数窗口组成最后一对，或把一对都固定在非零目标值上。它们只改变绝对误差的常数因子，剩下的对数与 $d/2$ 相差 $O(1)$。

## 2. 对角值的一阶差是正矩序列

对整数 $j\ge0$ 写

$$
f(j)=H_\epsilon(\sqrt j,\sqrt j)=e^{-2\pi\epsilon j}w(\sqrt j)^2 .
$$

当 $j>0$ 时，$w(\sqrt j)^2$ 等于二维标准高斯在正方形 $[\sqrt j/2,\sqrt j]^2$ 内的积分。取

$$
\theta_0=\arctan(1/2),\qquad
\theta_1=\arctan 2,\qquad
\rho_-=\frac1{2\min(\sin\theta,\cos\theta)},\qquad
\rho_+=\frac1{\max(\sin\theta,\cos\theta)}.
$$

在 $\theta_0\le\theta\le\theta_1$ 时，射线上的半径区间是 $[\sqrt j\,\rho_-,\sqrt j\,\rho_+]$。径向积分给出

$$
f(j)=\frac1{2\pi}\int_{\theta_0}^{\theta_1}
        \big(u_-^j-u_+^j\big)\,d\theta,\qquad
u_\pm=\exp\big(-\pi(2\epsilon+\rho_\pm^2)\big). \tag{4}
$$

$j=0$ 时两边都是零。由 $\rho_-^2\le5/4\le\rho_+^2$，置
$\gamma=\exp(-\pi(2\epsilon+5/4))$，则 $0<u_+\le\gamma\le u_-<1$。因此

$$
\begin{aligned}
g(j)&=f(j+1)-\gamma f(j)\\
&=\frac1{2\pi}\int_{\theta_0}^{\theta_1}
\left((u_- -\gamma)u_-^j+(\gamma-u_+)u_+^j\right)\,d\theta
=\int_{[0,1]} x^j\,d\mu(x), \tag{5}
\end{aligned}
$$

其中 $\mu$ 为正测度。公共阻尼同时进入 $u_\pm$ 和 $\gamma$，不会破坏正性。

需要一个**与阻尼一致**的定量下界。只考虑第一项，在

$$
\pi/6\le\theta\le\arcsin\sqrt{3/8}
$$

上有 $\rho_-^2=1/(4\sin^2\theta)\in[2/3,1]$。此时
$0<du_-/d\theta\le4\pi u_-$ 且 $\gamma/u_-\le e^{-\pi/4}$。
将第一项换元到 $x=u_-$，在区间

$$
I=[a,a+\delta]
=\big[e^{-\pi(2\epsilon+1)},\,e^{-\pi(2\epsilon+2/3)}\big]
$$

上得到

$$
d\mu(x)\ \ge\ \frac{1-e^{-\pi/4}}{8\pi^2}\,dx
\ \ge\ 2^{-8}\,dx,\qquad
\delta\ge e^{-11\pi}(e^{\pi/3}-1)>2^{-64}. \tag{6}
$$

前一个比较使用 $e^{\pi/4}>2$ 和 $\pi<4$，后一个可用 $\pi<22/7$、$\log 2>2/3$。两项的正性使保留一个子区间即可。

## 3. 一维 Hankel 矩阵的最小特征值

令 $H_k=(g(i+j))_{0\le i,j<k}$。由式 (5)、(6)，对任意复向量 $\boldsymbol v$ 和 $p(x)=\sum_{i=0}^{k-1}v_i x^i$ 有

$$
\boldsymbol v^*H_k\boldsymbol v
 \ge 2^{-8}\int_I |p(x)|^2\,dx . \tag{7}
$$

为控制右侧，取移位 Legendre 多项式

$$
L_j(t)=\frac1{j!}\frac{d^j}{dt^j}\big(t^j(t-1)^j\big)
=\sum_{i=0}^j(-1)^{j-i}\binom ji\binom{j+i}{i}t^i .
$$

其系数绝对值和不超过 $8^j$。分部积分 $j$ 次，边界项因端点零点重数为 $j$ 而消失，所以 $L_j$ 与所有低次多项式在 $[0,1]$ 上正交。又

$$
\int_0^1 L_j(t)^2\,dt
=\binom{2j}{j}\int_0^1 t^j(1-t)^j\,dt=\frac1{2j+1},
$$

最后的积分由重复分部积分得到。因此
$\psi_j(x)=\sqrt{(2j+1)/\delta}\,L_j((x-a)/\delta)$ 在 $I$ 上标准正交。由于 $0\le a\le1$，每个 $\psi_j$ 的系数向量二范数至多

$$
\sqrt{(2j+1)/\delta}\,(16/\delta)^j .
$$

把 $p$ 在 $\psi_0,\ldots,\psi_{k-1}$ 中展开，对系数向量用 Cauchy 不等式得

$$
\|\boldsymbol v\|_2^2
\le \frac{k^2}{\delta}(16/\delta)^{2(k-1)}
    \int_I|p(x)|^2\,dx .
$$

代入式 (7)，用 $k^2\le 2^{2k}$，得到一个留有余量的显式界

$$
\lambda_{\min}(H_k)\ \ge\
 2^{-8}\,\delta\,k^{-2}(\delta/16)^{2(k-1)}
 \ \ge\ 2^{-140 k}. \tag{8}
$$

## 4. 节点秩上界与目标秩下界

令 $T_i$ 表示把第 $i$ 个整数参数 $j_i$ 增加一的算子。给定对角样本函数 $V(\boldsymbol j)$，定义一个 $k^r$ 阶矩阵

$$
\mathcal M(V)_{\boldsymbol a,\boldsymbol b}
=\left[\prod_{i=1}^r(T_i-\gamma)\,V\right](\boldsymbol a+\boldsymbol b),
\qquad \boldsymbol a,\boldsymbol b\in\{0,\ldots,k-1\}^r . \tag{9}
$$

用到的各个 $j_i$ 至多为 $2k-1$。目标的对角样本为 $\prod_i f(j_i)$，故其矩阵恰为 $H_k^{\otimes r}$，最小奇异值由式 (8) 至少为 $2^{-140kr}$。

看式 (1) 中的一个节点。若 $t>0$，对角上的每个角为

$$
e^{-2\pi\epsilon' j}K(t,\alpha\sqrt j,\beta\sqrt j)
=\frac1{4\pi\mathrm i t}\sum_{\omega=\pm1}\omega
\left[
e^{-\pi(2\epsilon'+A^2(\alpha^2+\beta^2))}
\mathrm e(\omega AB\alpha\beta)
\right]^j . \tag{10}
$$

因此四个角合计至多八个指数序列 $\lambda^j$。一阶差只改变指数序列的系数，而 $(\lambda^{a+b})_{a,b}$ 的秩至多为一。$t=0$ 时四个角合计为 $j e^{-2\pi\epsilon' j}/2$，一阶差后仍是一次多项式乘指数，Hankel 秩至多为二。于是单个多维节点给出的矩阵是 $r$ 个秩至多八的矩阵的张量积，从而

$$
\operatorname{rank}\mathcal M(V_{\mathcal A})\le M\,8^r . \tag{11}
$$

若每个样本误差至多 $2^{-3n/4}$，式 (9) 的单个元素误差至多 $(1+\gamma)^r2^{-3n/4}$。用 Frobenius 范数界定算子范数，得

$$
\|\mathcal M(V_{\mathcal A})-H_k^{\otimes r}\|_2
\le k^r 2^r 2^{-3n/4}
\le 2^{kr-3n/4}< 2^{-140kr}.
$$

最后用 $1+\log_2 k\le k$ 和 $n\ge256kr$。所以 $\mathcal M(V_{\mathcal A})$ 对每个单位向量的像都非零，秩必为 $k^r$。结合式 (11) 得到命题 1。

## 5. 只在半整数网格上要求准确

实际求积中的仿射参数为有理数，命题 1 用到的 $\sqrt j$ 未必有理。本节给出两种传递方法。若规则对全部实参数准确，直接使用命题 1 即可。

### 5.1 有限精度的有理近似

假设 $\sum_a |c_a|\le2^{bn}$，其中 $b\ge0$ 固定。这包括正文求积和外推中的绝对权重预算。记

$$
R=\lceil\sqrt{2k}\rceil+2,\qquad
C_R=16(R+1)^2\exp(12\pi+4\pi(R+1)).
$$

单对的目标和节点因子在 $x=y=z$ 的对角上都是 $z$ 的整函数。在 $|\Re z|\le R$、$|\Im z|\le1$ 时，两者的模均不超过 $C_R$，对 $t$ 一致。事实上

$$
w(z)=z\int_{1/2}^1 e^{-\pi z^2 q^2}\,dq,
$$

而带阻尼的单角可写成

$$
\frac{AB}{t}\alpha\beta z^2
e^{-\pi(2\epsilon'+A^2(\alpha^2+\beta^2))z^2}
\int_0^1\cos(2\pi AB\alpha\beta z^2 q)\,dq.
$$

$|AB/t|\le2$，零点取极限。由 $-\Re(z^2)\le1$、$|\Im(z^2)|\le2R$ 和 $2\epsilon'+A^2(\alpha^2+\beta^2)\le12$，四角之和满足所给界。记对角误差函数为

$$
D(\boldsymbol z)=\mathcal A(\boldsymbol z,\boldsymbol z)
                 -\mathcal H_\epsilon(\boldsymbol z,\boldsymbol z).
$$

在上述区域的 $r$ 重积上有

$$
|D|\le B_D=(1+2^{bn})C_R^r . \tag{12}
$$

特别地，对于 $d=2r=\Theta(\sqrt{n/\log_2 n})$，有 $\log_2 B_D\le bn+o(n)$，因为 $rR=O(\sqrt{nr}+r)=o(n)$。

按 $z_i$ 的半径一圆盘作 Cauchy 估计，在 $[0,\sqrt{2k}]^r$ 的实点上，各一阶偏导数绝对值不超过 $B_D$。将每个 $\sqrt j$ 换成向下取整的二进有理数 $\lfloor 2^q\sqrt j\rfloor/2^q$ 时，函数值改变至多 $rB_D2^{-q}$。只需

$$
q=n+\lceil\log_2(r B_D)\rceil+4=O(n)
$$

个二进小数位即可将此误差限制到 $2^{-n-4}$。这些有理数可用整数平方根生成。若在所有这些有理样本上误差至多 $2^{-n}$，原来的平方根样本上便满足命题 1。

### 5.2 宽度仅为指数于平方根的网格

还可以避免单个参数需要 $O(n)$ 个二进小数位。取

$$
S=2^{\lceil\sqrt n\rceil},\qquad
\mathcal G=\{(l+1/2)/S:\ l\in\mathbb Z,\ 0\le(l+1/2)/S\le R-1\}.
$$

这对应半整数端点 $-1/2$、宽度 $S$，并且是剩余类附录允许的细尺度参数。若需要把所有这些采样点都放在同一整数区间内部，可取长 $2^a S$ 的区间，其中 $2^a\ge R+1$ 且 $a=O(\log n)$，在第 $a$ 层取左端窗口。

**命题 2。** 设 $d=2r=\Theta(\sqrt{n/\log_2 n})$，$b\ge0$ 为常数，式 (1) 的权重满足 $\sum_a|c_a|\le2^{bn}$。如果在 $\mathcal G^r$ 的全部对角参数上 $|D|\le2^{-n}$，则对充分大的 $n$ 仍有式 (2)、(3)。

**证明。** 在一个目标点 $\boldsymbol x=(\sqrt{j_1},\ldots,\sqrt{j_r})$ 的各坐标，分别取 $q=\lceil4(b+3)\sqrt n\rceil$ 个连续的网格点，可从首个不小于该坐标的点起向右取。充分大的 $n$ 时 $q/S\le1/2$，每个点与目标坐标相距至多 $q/S$，均在所给网格上。记 $\mathcal I_i$ 为在第 $i$ 轴用这些点作 Lagrange 插值后在目标坐标求值的算子。其权重绝对值和至多

$$
\sum_{j=0}^{q-1}\frac{q^{q-1}}{j!(q-1-j)!}
=\frac{(2q)^{q-1}}{(q-1)!}\le 2^{3q}=:A_q .
$$

以目标坐标为心、半径一的圆套用 Cauchy 插值余项。其余坐标固定为网格点或原目标坐标。由式 (12)，单轴误差至多

$$
B_D\left(\frac{q/S}{1-q/S}\right)^q\le B_D(2q/S)^q.
$$

将恒等算子与 $\prod_i\mathcal I_i$ 之差逐项望远镜展开，得到

$$
|D(\boldsymbol x)|\le
A_q^r\,2^{-n}+r A_q^r B_D(2q/S)^q . \tag{13}
$$

$r q=O(n/\sqrt{\log n})=o(n)$，而 $q\log_2(2q)=o(n)$、$q\log_2 S\ge4(b+3)n$。因此第一项至多 $2^{-n+o(n)}$，第二项至多 $2^{bn-4(b+3)n+o(n)}$，两项之和小于 $2^{-3n/4}$。应用命题 1 即得结论。

这次插值只用于将误差假设传递到一组数学测试点。算法本身无须生成张量网格，也无须计算无理数参数。

## 6. 直接删减二进尺度组的另一条限制

本节只考虑 [剩余类附录](../paper/residue.tex) 中区间窗口的展开。固定整数长度 $L\ge2$、半整数端点 $a=-1/2$、$b=L-1/2$，记

$$
E_s(p)=\Phi((p-a)/s)-\Phi((p-b)/s),\qquad
s_j=L2^{-j},\qquad \Phi=F+1/2.
$$

使用恒等分解

$$
E_{s_J}(p)=E_L(p)
 +\sum_{j=1}^{J}\left[
  w\big((p-a)/s_j\big)-w\big((p-b)/s_j\big)
 \right].
\tag{14}
$$

当 $p\in\{0,\ldots,L-1\}$ 时，粗层及每个带外部符号的细层端点项均非负。假设 $J\ge J_0=\lfloor\log_2 L\rfloor$。对每个 $1\le j\le J_0$，有 $1\le s_j\le L/2$。取 $p$ 为 $a+s_j$ 的最近整数，遇到并列取区间内的点，则 $p$ 在上述区间内，并且

$$
1/2\le (p-a)/s_j\le3/2,\qquad
w\big((p-a)/s_j\big)\ge c_*=\tfrac14 e^{-9\pi/4}>0.
$$

这个下界直接来自积分区间的长度及其上被积函数的最小值。对 $d$ 个轴独立选定 $j_1,\ldots,j_d$ 并取相应的 $p_i$，这一组左端点窗口的乘积至少为 $c_*^d$。所有其他组也非负。

**命题 3。** 将 $d$ 份式 (14) 的乘积展开后，若只允许删去若干组，保留各组原有函数和原有系数，为了在全部内部整数点上以严格小于 $c_*^d$ 的误差逼近该乘积，至少要保留 $J_0^d$ 组。对原盒指示函数要求同样精度也得出该结论，因为内部点上 $0\le E_{s_J}\le1$。当 $\log_2 L=\Theta(\sqrt{n\log_2 n})$ 而 $d=\Theta(\sqrt{n/\log_2 n})$ 时，$2^{-n}<c_*^d$ 对充分大的 $n$ 成立，所需组数至少为 $n^{(1/2+o(1))d}$。

如果把同一细层的左右端点保留为一个差，每个差仍在内部非负，且大于等于左端点项。本节结论也适用于这种删减。这里不允许在删减后重新调整系数、改变窗口形状或增加其他补偿项。

## 7. 结论的适用边界

* 命题 1 和 2 讨论给定配对下的统一节点规则。它们允许稀疏网格、复权和公共阻尼外推。式 (11) 用到了各个节点在同一配对下的张量分解。如果不同节点使用不同配对，或在多对之间引入额外的二次交叉项，本文的秩证明无法直接应用。
* 命题 3 只限制在既有分解中保留原系数、删除整组的操作。若一种方案必须保留这些尺度组，并且每组都独立求值，且**每组都要对同一参数范围保证逐点精度**，则可把式 (2) 与 $J_0^d$ 相乘，得到 $n^{(3/4+o(1))d}$ 级别的节点总数。这是两个附加条件同时成立时的计数。单个固定输入通常只会访问有限的参数组合，也可以允许不同尺度的误差互相抵消。
* 本文计数的是节点数，未假定每个节点都必须调用一次独立的 theta 求值程序。共享数据、直接求出节点组合、对特定格或特定相位估计总误差，均可能绕开这个计数。即使统一逐点规则达到本文的节点下界，也不能据此推断一般算法的位时间下界。
* 若目标精度为 $2^{-P}$ 且 $P=\Theta(n)$，命题 1 可以直接把其中的 $n$ 换为 $P$。命题 2 的网格估计同样成立，调整 $q$ 的常数即可。只给出 $P=O(n)$ 的上界而不要求线性精度时，不能据此推出相同的节点下界。

因此，固定配对和统一逐点精度下，单靠重新挑选成对求积节点无法把 $d/4$ 这一主项消掉。若要得到 $2^{O(d\log\log n)}$ 或 $2^{O(d)}$ 的一般联合求积算法，仍须利用本模型之外的结构。
