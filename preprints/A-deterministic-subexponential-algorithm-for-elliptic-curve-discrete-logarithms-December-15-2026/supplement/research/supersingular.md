# 小维 Frobenius 轨道给出的生成集与二元超奇异曲线

本节用一条显式 Artin–Schreier 曲线构造点群生成集。生成集定理独立于离散对数算法。再以用户提供的第一份二元稿的乘法群多项式时间定理为前提，可得到一族超奇异曲线上的确定性多项式时间上界。输入不需要点阶、群阶分解或挠点基。文中所有时间均指经典确定性最坏位时间，未用 GRH。这是一项特殊情形结果。

## 1. 量化结论

设原域为 $\mathbb F_{2^m}$。对正整数 $d$ 定义 $w(d)$ 为使某个 $\mathbb F_2$ 可逆矩阵具有精确阶 $d$ 的最小维数，约定 $w(1)=0$。令

$$
 \lambda(m)=\min_{d\mid24m}\left(\frac{24m}{d}+w(d)\right).
 \tag{1}
$$

**定理。** 设在给定不可约多项式的 $b$ 次二元域中，有经典确定性 $\operatorname{poly}(b)$ 位算法求乘法元素的阶和两元素之间的最小非负离散对数，或报告无解。则对 $\mathbb F_{2^m}$ 上任意显式光滑超奇异长 Weierstrass 曲线及任意有理点 $P,Q$，可在

$$
 2^{O(\lambda(m))}\operatorname{poly}(m)
 \quad\text{位时间及}\quad \operatorname{poly}(m)\quad\text{工作位}
 \tag{2}
$$

内求出 $[i]P=Q$ 的最小非负解或报告无解。这里允许底点生成任意真子群。

特别地，若 $m=2^u-1$，取 $d=m$，乘以 $\mathbb F_{2^u}$ 的本原元是一个 $u$ 维见证，故 $\lambda(m)\le24+u$。这时 (2) 为多项式。一般地，只要 $w(m)$ 不超过 $O(m^{1/3}(\log m)^{2/3})$ 或 $(\log m)^{O(1)}$，取 $d=m$ 就分别得到第二或第三阶段的时间界。此处的阶条件加在**扩域次数**上，对椭圆曲线群阶没有光滑性要求。

第一份参考稿 [binary-logarithms.pdf](../../external-sources.md#binary-fields-pdf) 的主定理给出所用乘法群前提，版本见[索引](README.md)。这一步沿用该稿的结论，未在此重做其证明。第二份参考稿 [binary-elliptic-discrete-logarithms.pdf](../../external-sources.md#binary-elliptic-curves-pdf) 的[超奇异模型说明](../../external-sources.md#binary-elliptic-curves)给出下文使用的坐标变换。生成集思路与 [Shparlinski 和 Voloch 第 2 节](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/EC-Generators.pdf#page=3) 的仿射直线方法相关。这里用一个加性多项式同时处理特征二的全部共轭映射，直接证明生成性，不寻找单个最大阶点。

## 2. 轨道维数可有效计算

$\mathbb F_2[X]$ 中首一多项式 $D$ 的阶指最小的 $j>0$ 使 $D\mid X^j-1$。除 $d=1$ 外，$w(d)$ 等于阶为 $d$ 的最低多项式次数。一向用矩阵的最小多项式，另一向用伴随矩阵。将 $X^d-1$ 在 $\mathbb F_2$ 上分解，对每个不同不可约因子 $f$ 允许选 $f^e$，$0\le e\le v_f(X^d-1)$。每项的阶可在 $d$ 的因数中试算。乘积的阶是各项阶的最小公倍数。以当前最小公倍数为状态，按因子递推保存最小总次数与见证，即可用 $\operatorname{poly}(d)$ 位时间求出 $w(d)$ 及 $D$。枚举 (1) 及试除 $24m$ 都只用 $\operatorname{poly}(m)$ 时间。

令 $s$ 为不小于 $2w(d)+6$ 且同时被 $2$ 和 $24m/d$ 整除的最小整数。于是 $s=O(w(d)+24m/d)$，且 $24m\mid sd$。写

$$
 k=\mathbb F_{2^s},\qquad K=\mathbb F_{2^{sd}},\qquad
 \sigma(x)=x^{2^s}.
$$

用确定性多项式时间构造二元域及输入域嵌入，例如用 [Shoup 定理 3.2](https://www.shoup.net/papers/detirred.pdf) 和绝对迹分裂。子域 $k$ 是 $\ker(\sigma-1)$，可由二元线性代数表示。若 $d=1$，直接枚举 $E_0(k)$ 即可，其中 $E_0$ 的方程为 $y^2+y=x^3$。以下设 $d>1$。

正规基定理给出 $K$ 作为 $\mathbb F_2[X]$ 模同构于 $s$ 份 $\mathbb F_2[X]/(X^d-1)$ 的直和，$X$ 作用为 $\sigma$。选最小湮灭多项式为 $D$ 的 $\alpha_0\in K$。具体地，对每个 $f^e\parallel D$，取

$$
 u_f=\left(\frac{X^d-1}{f^e}\right)(\sigma)v_f,\qquad
 f^{e-1}(\sigma)u_f\ne0,
$$

其中 $v_f$ 可在二元基中找到，因为对应的复合算子非零。取 $\alpha_0=\sum u_f$，由互素性即得。其共轭轨道恰有 $d$ 项，二元张成维数为 $w(d)$。此构造也适用于 $d$ 偶时的重因子。

## 3. 同时处理共轭的加性多项式

将 $\alpha_0$ 乘某个 $b\in k^\times$ 得 $\alpha$，使

$$
 \operatorname{Tr}_{K/\mathbb F_2}(\alpha^3)=0,\qquad
 \beta=\alpha^2+\sqrt\alpha \ \text{的 }\sigma\text{ 轨道长为 }d.
 \tag{3}
$$

第一项是 $s$ 维二元空间上齐次二次型的零值条件，至少有 $2^{s-2}$ 个解，包含零。确实，若极化有非退化二维平面，则对其正交补的每个向量，平面上都能取到两个函数值。若极化为零，该函数是线性的。对于第二项，$x^2+\sqrt x$ 的核为 $\mathbb F_4\subset k$。若非平凡 $\sigma^j$ 固定 $\beta$，则 $b(\sigma^j\alpha_0+\alpha_0)\in\mathbb F_4^\times$，故 $\sigma^{2j}\alpha_0=\alpha_0$，只能有 $d$ 偶且 $j=d/2\bmod d$。这至多排除三个 $b$。因此可枚举 $k$ 找到所需的 $b$。取 $c\in K$ 使 $c^2+c=\alpha^3$。

记 $\beta_i=\sigma^i\beta$，$W=\operatorname{span}_{\mathbb F_2}\{\beta_i\}_{i<d}$，$r=\dim W$。因 $x\mapsto x^2+\sqrt x$ 是与 $\sigma$ 可交换的二元线性映射，$1\le r\le w(d)$。构造

$$
 U(B)=\prod_{\gamma\in W}(B+\gamma)=
 \sum_{i=0}^r u_i B^{2^i},\qquad
 L(t)=\sum_{j=0}^r l_j t^{2^j},\qquad
 l_j^{2^{r-j}}=u_{r-j}.
 \tag{4}
$$

按基逐次扩大 $W$ 时，加入向量 $v$ 的更新为 $U\leftarrow U^2+U(v)U$，从 $U(B)=B$ 开始。这同时证明 $U$ 是加性多项式并保证只需保存 $r+1$ 个系数。因 $W$ 对 $\sigma$ 稳定，$U,L$ 的系数都在 $k$ 中，$l_0=1$ 且 $l_r\ne0$。

对每个 $\gamma\in W$，取 $h_{-1}=0$，令

$$
 h_j=\gamma l_j+h_{j-1}^2,\qquad
 D_\gamma(t)=\sum_{j=0}^{r-1}h_j t^{2^j}.
$$

由于 $h_r=U(\gamma)=0$，有精确恒等式

$$
 D_\gamma^2+D_\gamma=\gamma L,\qquad
 \deg D_\gamma<2^r,\qquad D_{\gamma+\gamma'}=D_\gamma+D_{\gamma'}.
 \tag{5}
$$

这使得下面只需一条在 $k$ 上显式定义的曲线。

## 4. 曲线及其点群像

令 $C/k$ 为下式的光滑射影模型。

$$
 Y^2+Y=L(t)^3 .
 \tag{6}
$$

将右边的偶次幂用加性平移依次降成奇次幂。因为 $L^3=L^2L$，次数为 $2^{r+1}+1$ 的奇次项有非零系数 $l_r^2l_0$，其余奇次项更低。最高偶次项降一次后次数至多 $3\cdot2^{r-1}<2^{r+1}+1$。故这个 Artin–Schreier 扩张几何连通，无穷远处只有一个点 $\infty\in C(k)$，由单极点的亏格公式 $g(C)=2^r$。也可从无穷远处的不同指数 $2^{r+1}+2$ 直接用 Riemann–Hurwitz 公式得出。仿射方程因对 $Y$ 的导数为 $1$ 处处光滑。

写 $\alpha_i=\sigma^i\alpha$，$c_i=\sigma^ic$。下列 $K$ 上的共轭映射均将 $\infty$ 送到 $O$。

$$
 \begin{split}
 \pi_i:C&\longrightarrow E_0,\qquad E_0:\ y^2+y=x^3,\\
 x&=L(t)+\alpha_i,\\
 y&=Y+\sqrt{\alpha_i}\,L(t)+c_i+D_{\beta_i}(t).
 \end{split}
 \tag{7}
$$

把 (5) 代入可直接验证方程。各映射的次数为 $2^r$，因为 $[K(C):K(L(t))]=2\cdot2^r$ 而 $[K(E_0):K(x)]=2$。记 $J$ 为 $C$ 的 Jacobian。对推前和拉回有

$$
 \pi_{i*}\pi_j^*=[2^r]\ \ (i=j),\qquad
 \pi_{i*}\pi_j^*=0\ \ (i\ne j).
 \tag{8}
$$

对角等式为有限曲线映射的标准次数公式。对 $i\ne j$，在代数闭包上取 $v\in\ker L$ 使 $D_{\beta_i+\beta_j}(v)\ne0$。这样的 $v$ 存在，因为 $L$ 可分且次数为 $2^r$，(5) 给出的非零多项式次数严格更小。所有 $D_{\beta_a}(v)$ 都在 $\mathbb F_2$ 中。于是自同构 $(t,Y)\mapsto(t+v,Y)$ 在 $\pi_i,\pi_j$ 上的作用一正一负，因 $E_0$ 的取负是 $y\mapsto y+1$。把此自同构的推前和拉回插入 $\pi_{i*}\pi_j^*$ 中，得到该同态等于自身之负。阿贝尔簇间的同态群无挠，故为零。此处须使用同态群中的整数乘二，不能把它当成底域中的零标量。

**生成集定理。** 点集 $\pi_0(C(k))$ 生成 $E_0(K)$。

**证明。** 由 [Voloch 关于有理点生成 Jacobian 的定理](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/jac3.pdf#page=1)，当 $|k|\ge(8g-2)^2$ 时，$[R-\infty]$ 在 $R\in C(k)$ 上生成 $J(k)$。这里 $g=2^r\ge2$ 且 $s\ge2r+6$，满足条件。对任意 $T\in E_0(K)$，

$$
 V_T=\sum_{j=0}^{d-1}\pi_j^*(\sigma^j T)\in J(k),\qquad
 \pi_{0*}V_T=[2^r]T,
 \tag{9}
$$

因为 $\sigma$ 循环置换求和项，第二式由 (8) 得到。$E_0$ 没有非平凡几何二阶点，故 $[2^r]$ 在 $E_0(K)$ 上可逆。于是 $\pi_{0*}(J(k))=E_0(K)$，且 $\pi_{0*}[R-\infty]=\pi_0(R)$。证毕。

算法只枚举 $t\in k$ 并解 (6) 的二元线性方程，然后使用 (7)。无需构造 Jacobian，也无需在计算中表示 $V_T$。枚举至多 $2^{s+1}+1$ 个点，可逐个输出，空间为 $\operatorname{poly}(sd)$。

## 5. 从生成集到最小非负解

超奇异长 Weierstrass 方程在特征二有 $a_1=0$ 且 $a_3\ne0$。为完整起见，先取 $\gamma^3=a_3$，用 $x=\gamma^2X,y=\gamma^3Y$ 得

$$
 Y^2+Y=X^3+b_2 X^2+b_4 X+b_6 .
$$

三次式有根或不可约，故 $\gamma$ 可取在原域的三次扩张中。令
$$
 v^4+v=b_2+b_4^2,\qquad u=v^2+b_4,\qquad
 w^2+w=v^3+b_2v^2+b_4v+b_6 .
$$
在原域六次扩张上，Frobenius 对第一式的四个根作平移，因为根差构成 $\mathbb F_4$。故十二次扩张中可取 $v$，二十四次扩张中可取 $w$。代入 $X=x+v,\ Y=y+ux+w$ 即得 $E_0$，所有点坐标都在 $K$ 中。开三次根用绝对迹分裂，另两式用二元线性代数。以下沿用 $P,Q$ 记变换后的点。

设 $F$ 为平方 Frobenius。在 $E_0$ 上，仿射点处切线的斜率为 $x^2$，第三个交点为 $(x^4,y^4)$，故 $F^2=[-2]$。由 $sd$ 为偶数得到

$$
 E_0(K)=\ker(F^{sd}-1)=E_0[A],\qquad
 A=2^{sd/2}-(-1)^{sd/2}.
 \tag{10}
$$

这是完整的几何 $A$ 挠点群，$A$ 为奇数，且 $\mu_A\subset K$。对第 4 节给出的每个 $T$，用 Weil 配对计算

$$
 a_T=e_A(P,T),\qquad b_T=e_A(Q,T).
$$

不需要 $A$ 的分解。可用[归一化 Miller 函数的公式](https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=12)。两点重合或有一项为 $O$ 时配对为 $1$。两个不同有限点时，递推中间直线商在求值点可能有零或极点，逐次只保存赋值和非零首项，乘除和平方均能准确更新。有限点的局部参数可取横坐标之差，直线与光滑三次曲线的交数至多为三，故对各直线只需常数阶展开。在 $O$ 按同一局部参数归一化即可。最终 Miller 函数除子支撑在其底点和 $O$，在另一个不同有限点处赋值为零。整个计算用 $\operatorname{poly}(sd)$ 位时间与空间。

对每项调用第 1 节的乘法群算法，求 $a_T$ 的阶 $r_T$ 及 $a_T^{i_T}=b_T$ 的解。若某项无解即拒绝。否则用广义中国剩余定理逐项合并 $i\equiv i_T\bmod r_T$，不相容时也拒绝。合并后的模数为

$$
 R=\operatorname{lcm}_T r_T=\operatorname{ord}(P).
 \tag{11}
$$

确实，任意整数 $j$ 被全部 $r_T$ 整除等价于 $[j]P$ 与生成集逐项配对为 $1$，由生成性与 Weil 配对的非退化性等价于 $[j]P=O$。同理，全部同余成立等价于 $[i]P-Q=O$。输出合并余数在 $[0,R)$ 中的代表即可。$P=O$ 或 $Q=O$ 时上述论证照样适用，也可单独处理。

整个过程中只保存当前点、当前模数与余数以及各多项式时间子程序的工作区。$sd=O(m^2)$，故合计位时间为 $2^{s}\operatorname{poly}(m)$，工作位为 $\operatorname{poly}(m)$，得到 (2)。

## 6. 边界及缩尺核查

若 $m$ 是奇素数，则 $w(m)=\operatorname{ord}_m(2)$。当此阶很大时，(1) 中含 $m$ 的 $d$ 都要求至少这个维数，不含 $m$ 的 $d$ 都有 $24m/d\ge m$。对 $m=2^a$，阶为 $2^j$ 的矩阵在特征二的最小维数为 $2^{j-1}+1$（$j>0$），因为 $X^{2^j}-1=(X+1)^{2^j}$。此时 (1) 在 $\Theta(\sqrt m)$ 量级。可见仅靠 (1) 不能完成一般情形的第二阶段。这个例子还给出超奇异二元曲线某些次数上的 $2^{O(\sqrt m)}$ 多项式空间界。

[固定样例](../../../../experiments/ec-dlog/research/test_supersingular.py)对七组 $(s,d)$ 逐项检查了 (3) 至 (7)，包括偶次扩张和重因子。测试中的小域是生成集定理的实例，无需满足从原域作二十四次扩张的约定。对每组只取按固定顺序出现的少量曲线点，计算它们两两配对值的阶的最小公倍数。它等于 $A$ 时即证这些点已生成全群，因为对每个 $\ell^e\parallel A$ 都有一对点的行列式模 $\ell$ 可逆。这只是一个独立的缩尺检验，测试可调用 Sage 的乘法阶例程，定理算法不依赖该例程。[记录](../../../../experiments/ec-dlog/research/test_supersingular.log)对应的 $d$ 为 $3,5,7,9,15,4,6$，亏格从 $4$ 至 $64$。这里没有把小例的点数外推为最坏情形保证。
