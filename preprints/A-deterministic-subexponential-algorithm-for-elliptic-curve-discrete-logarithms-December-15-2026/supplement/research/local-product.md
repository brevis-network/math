# 用短局部展开检验多组点之和

**结论。** 给定任意多张候选点表，在每张表内选择一个点。只要有一个素于特征的公共消去数，就能给各点独立附上一个长度仅与表数成正比的单变量级数。选定点之和为零，当且仅当相应级数乘积属于一个固定的低维线性空间。允许选择重复的点、逆点及原点。即使有点的出现次数是特征的倍数，也能完整检测。

与[对称主子式](principal-readout.md)的判据相比，这里不限制每个位置只有两个选项，也不需要有互异的横坐标。检验可进一步改写成 $O(d)$ 个标量等式，每个等式是一组至多 $O(d^2)$ 项的乘积和，每项对 $d$ 张表分别查一次标量再相乘。这里 $d$ 为表数。判据覆盖一般曲线的非特征分量，尚未得到在第二阶段预算内找出满足等式的选择的算法。

## 1. 局部定义

设 $k=\mathbb F_q$，$p=\operatorname{char} k$，$E/k$ 为光滑椭圆曲线，$P_1,\ldots,P_d\in E(k)$，$d\ge1$。给定 $M\ge1$ 使 $p\nmid M$、$[M]P_i=O$。不要求 $M$ 为奇数。固定 $O$ 处参数 $u=-x/y$。对 $T\ne O$ 取规范化 Miller 函数
$$
 \operatorname{div} f_{M,T}=M[T]-M[O],\qquad
 f_{M,T}=u^{-M}(1+O(u)).
$$
置 $f_{M,O}=1$。在 $k[[u]]$ 中定义
$$
 h_T^M=u^M f_{M,T},\quad h_T(0)=1\quad(T\ne O),
 \qquad h_O=u.
 \tag{1}
$$
首项为一且 $M$ 在 $k$ 中可逆，故所需根存在唯一，无须在 $k^\times$ 上求 $M$ 次根。允许 $M$ 与 $q-1$ 有公因子。

取
$$
 L=8d+1,\qquad R=k[u]/(u^L),\quad
 V_d=\{u^d f\bmod u^L:f\in L_E(d[O])\}\subset R .
$$
这里 $L_E(D)$ 为极除子不超过 $D$ 的函数和零组成的空间。$\dim_k V_d=d$，因为 $L_E(d[O])$ 的非零元素在 $O$ 不能有正零阶，截断不丢失整个非零元素。其基可用 $u^d x^i$ 和 $u^d x^j y$，其中 $2i\le d$、$2j+3\le d$。

**定理 1。** 在上面的约定下
$$
 \boxed{\qquad P_1+\cdots+P_d=O
 \quad\Longleftrightarrow\quad
 h_{P_1}\cdots h_{P_d}\bmod u^L\in V_d.\qquad}
 \tag{2}
$$
更强地，若右式成立，则唯一对应的 $f$ 满足
$$
 \operatorname{div} f=\sum_{i=1}^d [P_i]-d[O].
$$

## 2. 为什么一次截断能检测所有重数

**必要性。** 若点和为零，按属一曲线的[主除子判据](https://ocw.mit.edu/courses/18-783-elliptic-curves-spring-2021/94cf817bccece2b52ba143a8164a3a7c_MIT18_783S21_notes23.pdf#page=7)，取上式除子的主函数 $f$，在 $O$ 处首项系数取一。由于 $f^M$ 和 $\prod f_{M,P_i}$ 的除子及该首项一致，两者相等。取局部首项系数为一的根，得到 $u^df=\prod h_{P_i}$，从而任意截断均相符。

**充分性。** 取匹配截断的 $f$。令 $b$ 为所选原点数，则 $\prod h_{P_i}$ 的阶为 $b\le d$，故 $f\ne0$ 且 $\operatorname{ord}_O f=b-d$。令
$$
 A=\operatorname{div} f-\sum [P_i]+d[O],\qquad
 J= f^M/\prod f_{M,P_i}.
$$
则
$$
 \operatorname{div}J=MA,\quad A_O=0,\quad
 \deg A_+=\deg A_-\le d,\quad J=1+O(u^{L-b}).
 \tag{3}
$$
次数界来自 $A=(\operatorname{div} f+d[O])-\sum[P_i]$ 为两个有效 $d$ 次除子之差。最后一式先除去局部共同首项 $u^b$，再升到 $M$ 次幂。

若 $A\ne0$，则 $J$ 非常值。反复取函数域中的 $p$ 次根，写为 $J=J_0^{p^e}$，其中 $dJ_0\ne0$。这里 $dJ_0$ 表示函数微分。光滑曲线在完美基域上有 $\ker d=k(E)^p$，亦可先扩到代数闭域，见 [Stacks Project，引理 53.13.3 及其证明](https://stacks.math.columbia.edu/tag/0CCY)。非零的除子阶保证此过程必停。因 $p\nmid M$，
$$
 p^e\mid A_R\quad\text{对每个几何点 }R,\qquad p^e\le d,
 \qquad |\operatorname{supp}A|\le 2d/p^e .
$$
取非零有理微分 $\eta=dJ_0/J_0$。每个可能的极点至多简单，且都在 $\operatorname{supp}A$ 中。属一曲线上微分除子次数为零，故
$$
 \operatorname{ord}_O\eta\le 2d/p^e.
$$
另一方面 (3) 及 Frobenius 的局部展开给出
$$
 J_0=1+O\big(u^{\lceil(L-b)/p^e\rceil}\big),\qquad
 \operatorname{ord}_O\eta\ge\lceil(L-b)/p^e\rceil-1>2d/p^e.
$$
矛盾，因而 $A=0$。这也解释了重复点的处理。若直接对 $J$ 取一次对数微分，则它可能恒为零，必须先去掉函数域中的全部 $p$ 次幂。这个去幂过程只用于证明。

**较短的截断。** 以上不等式只需要 $L>b+p^e+2d$。若 $b=d$，点和已知为零。若 $b<d$，还可由 $A_O=0$ 得 $\deg A_+\le d-b$，从而 $p^e\le d-b$。因此统一取 $L=3d+1$ 也够用。后文和检验使用这个较短的值。

## 3. 预处理与表的构造

用长方程在 $O$ 处展开 $x,y$。例如令 $v=-1/y$，由
$$
 v=u^3+a_1uv+a_2u^2v+a_3v^2+a_4uv^2+a_6v^3
$$
逐项求出 $v$，再用 $x=u/v,y=-1/v$。对每个点用 [Miller 的二进制直线递推](https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=12) 求 $f_{M,T}$。中间函数的除子为
$$
 j[T]-[[j]T]-(j-1)[O].
$$
每个因子在 $O$ 处只需保留阶的二进制整数、非零首项和首项后 $L$ 项。直线及竖线各自至多有三阶极点，碰到互逆点即用竖线，有一项为原点时使用单位。乘法、除法和平方只在去掉首项后的单位级数中进行，精度不随加法链累积损失。最后除去首项系数做归一化。

在 (1) 中逐次解出 $h_T$ 的系数。第 $j$ 项的新未知数系数为 $M$，常数部分可用截断环二进制乘方求得。所用成本为 $\operatorname{poly}(d,\log M,\log q)$ 位时间和工作位。对整个输入预先构造 $V_d$ 的基和一个核恰为 $V_d$ 的矩阵 $A_d$。这些线性代数成本也在该界内。

取任意 $d$ 张表 $\mathcal S_1,\ldots,\mathcal S_d$，每表至多 $B$ 项，允许只有一个固定项。全部预处理所需的位时间和工作位为
$$
 B\operatorname{poly}(d,\log M,\log q).
 \tag{4}
$$
对一组选项 $t_i$，按相应点取 $H_i=h_{\mathcal S_i(t_i)}\bmod u^L$。每个 $H_i$ 取小于 $L$ 次的代表。在普通多项式环中，未截断的乘积次数至多
$$
 D_*=d(L-1)=3d^2.
$$
选 $D_*+1$ 个不同标量 $v_j$，必要时取显式小扩域 $k'$。若基域太小，取满足要求的最小扩域次数，域大小至多 $q(D_*+1)\le(D_*+1)^2$，可直接穷举构造。大基域按幂基顺序取不同标量即可。在这些点插值，保留前 $L$ 项再施行 $A_d$，得到只依赖于 $E,d$ 和节点的固定矩阵 $C$。写 $b_{ij}(t_i)=H_i(v_j)$，则 (2) 等价于
$$
 \boxed{\qquad
 \sum_{j=0}^{D_*} C_{sj}\prod_{i=1}^d b_{ij}(t_i)=0
 \quad (1\le s\le L-d).\qquad}
 \tag{5}
$$
允许标量表中含有零。构造全部标量表也满足 (4)。所有等式共用同一组乘积项。

## 4. 输入如何接入

对原问题先求群阶，分开特征幂及素于特征的分量。特征幂部分按[原稿第 2 节](../paper/algorithm.tex)用对数微分或小特征逐位比较，时间为 $n^{O(1)}$。其余部分取已知群阶的相应因子为 $M$。给定下标区间，可以用前缀差或首个不同数位把它拆成 $O(d)$ 个不交的进制盒。取前 $d-1$ 张表为各位置上的 $[t_i B^i]P$，最后一张表只有 $-Q$，允许把区间左端平移并入这一项。点和为零恰好检测命中。计算正周期时改用相应平移后的零目标。没有要求 $Q$ 在 $P$ 生成的子群中。

写 $n=3+\lceil\log_2 q\rceil$，取 $d-1\asymp(n/\log_2 n)^{2/3}$，$B=2^{\lceil n/(d-1)\rceil}$。则 (4) 的预处理在第二阶段预算内，标量等式数为 $O(d)$，共享乘积项数为 $O(d^2)$。在首次覆盖未知点阶的二次幂前缀和后续的一个周期内，仍可保证每次查询至多一个解，见[区间证明](../SHORT_PROOF.md)第 1 节。

**还有哪一步。** 需要在上述表中找出满足 (5) 的一组选项，或排除全部选择。已知一组选择时检查它只需多项式时间，直接搜索仍可能经过 $B^{d-1}$ 组选项。把乘积条件作为系数写短，并不会自动把这个搜索变成低维线性消元。这里未推导一般曲线的第二阶段时间界。

## 5. 重数及插值的小例

还可用一次截断幂取代第 3 节的逐项开根。取 $P_*=p^e\ge L$。对 $1+uR$ 中任一元素有 $g^{P_*}=1$，所以 $g^{M^{-1}\bmod P_*}$ 就是唯一的局部 $M$ 次根。逆元只在模 $p^e$ 的整数环里求。这个步骤与有限域非零元素的群阶无关。

运行 `sage -python research/test_local_product.py`。[检验](../../../../experiments/ec-dlog/research/test_local_product.py)直接按上述幂运算及规范化直线的单位部分生成各级数。用 $L=3d+1$，$d\in\{1,2,3,4,7,9\}$，分别与真实点和比较。[九个小模型](../../../../experiments/ec-dlog/research/test_local_product.log)中有八个把 $M$ 取成模 $q-1$ 不可逆的数。1,653 组选择中有 736 次零和，917 次非零和。1,225 组含重复点，508 组含原点。另在四张表上用小扩域插值，逐坐标检查 108 组选择的 (5) 左侧与直接截断投影结果相同。

[Lean 文件](../../../../lean/ec-dlog/research/CornerProjection.lean)中的 `jet_contradiction` 核对了去掉不可分幂以后，局部零阶界与全局极点数界在 $L=3d+1$ 时的矛盾。其输入包含已证明的几何不等式，未形式化微分或正规曲线的除子理论。
