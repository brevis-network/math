# 从平移范数到两个多项式的线性方程

给定显式有限域 $k=\mathbb F_q$、光滑长 Weierstrass 曲线 $E/k$、非零点 $P$ 及任一个使 $[M]P=O$ 的正奇数 $M$。不需要 $P$ 的真实阶 $r$，允许特征整除 $M$ 或 $r$。最后一节说明如何从一般输入调用。下文 $[V]$ 作为除子记号时指一个点。

写
$$
 t=(M-1)/2,\qquad a=\lfloor t/2\rfloor,\qquad b=\lceil t/2\rceil,
 \qquad U=x(R+P),\quad V=x(R-P).
$$
$R$ 是曲线上变量。取 $O$ 处首项归一化的 [Miller 函数](https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=12) $f_{M,P}$，定义
$$
 \operatorname{div} f_{M,P}=M[P]-M[O],\qquad
 g_M(R)=f_{M,P}(R)/(x(R)-x(P))^t .
$$
考虑以下在函数域中成立的**齐次线性方程**，未知是两个单变量多项式。
$$
 \boxed{\quad A(U)=g_M(R) B(V),\qquad \deg A\le a,\quad \deg B\le b.\quad}
 \tag{1}
$$
它的描述只需 $\operatorname{poly}(\log q+\log M)$ 位。以下给出解空间的结构和读数方式。还没有达到第二阶段所需的压缩求解时间。

## 1. 结论与读数

记解空间为 $\mathcal K_M$。设
$$
 M=(2k_0+1)r,\quad j_*=\lfloor k_0/2\rfloor,\quad
 c=k_0-2j_*,\quad r=4s+1+2\epsilon,\quad \epsilon\in\{0,1\}.
$$

**定理。** 有 $\dim_k\mathcal K_M=j_*+1$。所有非零解的商 $A/B$ 完全相同，且是[平移范数方程](shift-norm.md)的一个解。即使 $M/r$ 很大，也可以只用以下四类线性泛函读出指定位置。

对 $S=[i]P\ne O$，$0<i<r$，取 $Z=[2]S-P$。若 $Z\ne O$，令 $z=x(Z)$，对 $A$ 记
$$
 e_A=\min_{(A,B)\in\mathcal K_M}
   \min(2,\operatorname{ord}_z A).
$$
零多项式的阶为无穷。先检查 $A(z)$ 是否在解空间上恒零。若否，$e_A=0$。若是，再检查 $A'(z)$ 是否恒零，非恒零取一，恒零取二。对 $B$ 同样定义 $e_B$。若 $Z=O$，将两多项式都齐次化到上界 $b$，把两次检查换成次数 $b$ 和 $b-1$ 的系数。

有
$$
 \begin{aligned}
 Z\ne O:\quad &(e_A,e_B)=(c+1_{2\mid i},\,c+1_{2\nmid i}),\\
 Z=O:\quad &e_A-e_B=\epsilon .
 \end{aligned}
 \tag{2}
$$
特别地，无须知道 $k_0$、$c$ 或 $r$ 就能使用
$$
 \boxed{\qquad i\ \text{为偶数}\quad\Longleftrightarrow\quad e_A>e_B.\qquad}
 \tag{3}
$$
在无穷远处可能出现 $e_A=e_B$，这给出奇下标。只判断一个任意非零解的两个值是否为零会受到公共因子的影响。

## 2. 真实阶对应的解

设 $h=(r-1)/2$。取
$$
 A_0(X)=\prod_{i=0}^{s-1}(X-x([4i+3]P)),\qquad
 B_0(X)=\prod_{i=0}^{s+\epsilon-1}(X-x([4i+1]P)).
$$
由[平移范数的显式解](shift-norm.md)，$G=A_0 B_0$ 是以非零子群点的不同横坐标为根的首一无重根多项式，次数为 $h$。记 $\mathcal H=\langle P\rangle$，$D_{\mathcal H}=\sum_{T\in\mathcal H}[T]$。则
$$
 \operatorname{div}_E G(x)=D_{\mathcal H}-r[O].
$$

先核对关键的线性等式
$$
 A_0(U)=c_0 g_r(R) B_0(V),\qquad c_0\in k^\times .
 \tag{4}
$$
$A_0(U)$ 的零点下标分为 $4i+2,-4i-4$，$0\le i<s$。$B_0(V)$ 的零点下标分为 $4i+2,-4i$，$0\le i<s+\epsilon$。在各自的零点表内没有重数。若 $\epsilon=0$，约去公共零点后，前者留下 $P$，后者留下 $O$。若 $\epsilon=1$，前者没有剩余，后者留下 $O,-P$。两种情况下再计入两处极点 $-P,P$，均得到
$$
 \operatorname{div}(A_0(U)/B_0(V))=(h+1)[P]-h[-P]-[O]
   =\operatorname{div}g_r .
$$
这证明了 (4)，包括 $s=0$ 的空积情形。

## 3. 任意奇消去数与完整的核

**存在性。** 因 $t=h+k_0 r$，
$$
 \operatorname{div}(g_M/g_r)=k_0r([P]-[-P])
       =\operatorname{div}\left((G(U)/G(V))^{k_0}\right).
$$
故存在非零常数 $\lambda$ 使
$$
 A_*=A_0 G^{k_0},\qquad B_*=\lambda B_0 G^{k_0}
 \tag{5}
$$
满足 (1)。其次数与上界之差为
$$
 a-\deg A_*=\left\lfloor\frac{\epsilon+k_0}{2}\right\rfloor,\qquad
 b-\deg B_*=\left\lceil\frac{\epsilon+k_0}{2}\right\rceil-\epsilon .
 \tag{6}
$$
两者中的较小者恰为 $j_*$。

**所有解的公共因子。** 对任一非零解，两多项式都非零，因为 $U,V$ 非常值。置 $C=A/A_*$ 和 $D=B/B_*$。由 (1)，$C(U)=D(V)$。把 $R$ 换成 $2P-R$，右端不变，故
$$
 C(x(R+P))=C(x(R-3P)).
$$
于是 $C(x)$ 在按 $4P$ 平移下不变。因 $r$ 奇，这使它在整个 $\mathcal H$ 下不变，所以 $C(U)=C(V)$，从而 $C=D$。

令 $\phi:E\to E/\mathcal H$ 为[可分商同源](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf#page=5)，取商曲线的横坐标 $x_1$，记 $W(x)=x_1(\phi R)$。这是 $k(x)$ 中的有理函数，在 $\mathcal H$ 的每点恰有二阶极点。因为 $A_*C$、$B_*C$ 是多项式，$C(x)$ 在 $E$ 上的极点只能位于 $\mathcal H$。它下降到商曲线后仍在取负下不变，且只有原点一个可能极点，所以是 $W$ 的多项式。这里使用的是固定域 $k(E/\mathcal H)^{[-1]}=k(x_1)$，在特征二仍成立。

反过来，任意 $C=F(W)$，若 $\deg F=j$，则它在每个非零子群点的横坐标处恰有 $2j$ 阶极点，在横坐标无穷远处恰有 $j$ 阶极点。因 $A_0,B_0$ 无公共根，有限处的必要且充分条件是 $2j\le k_0$。无穷远处两项的次数各增加 $j$，由 (6) 正好也要求 $j\le j_*$。于是有完整刻画
$$
 \mathcal K_M=
 \{(A_* F(W),B_* F(W)):F\in k[X],\ \deg F\le j_*\}.
 \tag{7}
$$
该表示只用于证明，不需要计算 $\phi$，也不需要输入它的核。维数和商的唯一性随即得到。

## 4. 为什么只需两个局部系数

由 (7)，在非零 $\mathcal H$ 点的任一横坐标处，两项的最小公共零阶恰为 $k_0-2j_*=c$。取 $F(W)=W^{j_*}$ 同时达到全部这些最小值。再用[平移范数式 (5)](shift-norm.md)在 $Z\ne O$ 时的精确阶，即得式 (2) 第一行。即使特征整除某些更高阶的重数，一阶导数仍准确区分重数一和至少二。

两多项式在解空间上所能达到的最高次数是
$$
 s+k_0h+j_*,\qquad s+\epsilon+k_0h+j_* .
$$
第二个最高次数与 $b$ 的差为 $\lceil(\epsilon+c)/2\rceil-\epsilon$，第一个与 $b$ 的差为 $\lceil(\epsilon+c)/2\rceil$，均不超过一。故 (2) 第二行成立。此时 $i=(r+1)/2$，它为偶数恰好对应 $\epsilon=1$。

## 5. 得到精确的矩阵问题

写 $x=x(R)$，$y=y(R)$。Miller 直线递推可用 $O(\log M)$ 次函数域运算给出 $g_M$ 的分子分母电路。保留形式 $g_M=(N_0(x)+yN_1(x))/D(x)$，不在求值点进行除法。即使中间碰到 $O$，仍可沿加法链使用相应的竖线或单位。次数为 $O(M)$，因为一次倍增使分子分母次数至多加倍再加常数，而按位加 $P$ 只多加常数。令 $u=x(P)$，则 $U,V$ 都有分母 $(x-u)^2$ 且分子为 $x$ 的低次多项式加上 $y$ 的常数倍。

将 (1) 乘以 $D(x)(x-u)^{2b}$，并按长方程把 $y^2$ 化回 $1,y$。比较两个系数多项式给出一个 $O(M)$ 行、$t+2$ 列的矩阵 $\mathcal A_M$。它的第 $j$ 个多项式列用幂运算就能描述，实际按一元多项式展开仍要计入其长度。对任一所需线性泛函 $\ell$，判定它在解空间上恒零等价于
$$
 \operatorname{rank}\begin{pmatrix}\mathcal A_M\\ \ell\end{pmatrix}
   =\operatorname{rank}\mathcal A_M .
 \tag{8}
$$
加上的一行或为几何序列，或为几何序列的一阶导数，或为坐标行。只需在 (8) 中求两秩是否相等。全部查询可并列给出。

一般输入由 Schoof 得群阶，先剥离二幂部分，并取余下奇因子为 $M$。对相应基点及目标点用[二进制读数规约](shift-norm.md)第 2 节和 (3)，至多做 $O(\log q)$ 次 (8) 判定。数位恢复的整数计算另有[Lean 证明](../../../../lean/ec-dlog/research/ShiftNorm.lean)。这个方法不依赖普通或超奇异的分类。若用显式消元，时间为 $M^{O(1)}\operatorname{poly}(\log q)$，未达到第二阶段。短电路给出的整列和少量附加行，不等同于已有快速的秩算法。

## 6. 精确小例

运行以下命令可在给定小模型上独立核对清分母后的矩阵。
~~~bash
sage -python research/test_linear_shift.py
~~~
[脚本](../../../../experiments/ec-dlog/research/test_linear_shift.py)用二进制直线链给出 $g_M$，逐项清分母并在完整多项式环上取核。构造核时未使用 (3) 的奇偶答案。随后与已知小点阶、显式因子、每个核基向量的交叉乘积及倍点序列比较。[记录](../../../../experiments/ec-dlog/research/test_linear_shift.log)含九种特征的 60 个矩阵，每个测试子群用 $M/r=1,3,5,7,9$。36 个矩阵的核不止一维，13 个矩阵的 $M$ 被特征整除。370 次位置查询包含 60 次无穷远处取值，130 次两个齐次值都为零。
