# 只知道消去数时的平移求和

给定显式有限域 $k=\mathbb F_q$ 上的光滑短曲线 $E:y^2=x^3+Ax+B$ 和 $P\in E(k)$。这里 $p=\operatorname{char} k\ge5$。给定奇数 $M$，$p\nmid M$，只要求 $[M]P=O$。记 $r=\operatorname{ord}(P)$、$D=M/r$、$H=\langle P\rangle$，这三个量都无需预先知道。取 $b=3+\lceil\log_2 M\rceil$，$n=3+\lceil\log_2 q\rceil$。采用[核多项式的短下标实现](kernel-oracle.md)，得下列两个手写候选结论。

* 任给 $Q\in E(k)$，可以判断 $Q\in H$。
* 可以判断 $r=M$。证明的后半段见[反演判据](order-reflection.md)。

两者各自的经典确定性位时间和工作位上界为
$$
       T_b=n^{O(1)}2^{(2+o(1))\sqrt{b\log_2 b}},
       \qquad S_b=n^{O(1)}2^{O(\sqrt b)} .                          \tag{1}
$$
不需要分解 $M$。没有要求 $H$ 在有理点群中有给定指数。若第二个判定为否，尚未给出相同成本内找回 $r$ 的算法。若第一个判定为是，求出 $Q$ 在 $H$ 中的序号仍需额外步骤。

## 1. 消去数带来的较大空间

取本原列 $a=(a_i)_{1\le i\le m}$，$a^ta=M$。记 $X=E^m$，$i:E\to X$ 为 $T\mapsto aT$，$A_1=\ker a^t$。与[平移投影](theta-projection.md)一样，在代数闭包上取
$$
 F:Z=E\times A_1\longrightarrow X,\qquad (T,W)\longmapsto i(T)+W.
$$
置 $L=\mathcal O_E([O])$，$\mathcal L=L^{\boxtimes m}$，$N=\mathcal L|_{A_1}$，$\mathcal B=F^*\mathcal L=L^M\boxtimes N$。$\ker F=\{(u,-i(u)):u\in E[M]\}$。令 $H^\perp$ 表示 $E[M]$ 中对 $L^M$ 的交换子配对与 $H$ 正交的子群。它的阶为 $M^2/r$，包含 $H$。定义
$$
  K=\big\langle (R,0), (u,-i(u)):\ R\in H,\ u\in H^\perp\big\rangle,
                  \quad Y=Z/K,\qquad f:Z\longrightarrow Y.        \tag{2}
$$
两部分交为零，故 $|K|=M^2$。在第一部分上，用
$$
                  L^M=\pi_H^*\mathcal O_{E/H}(D[O])
$$
给出的提升，其中 $\pi_H$ 是商映射。该同构来自 $H$ 的点和为零。第二部分上用 $\ker F$ 的自然提升。两组提升因正交而交换，给出 $K$ 作用。于是 $\mathcal B$ 下降到 $Y$ 上的丰沛线丛 $\Theta$，有 $h^0(\Theta)=h^0(\mathcal B)/|K|=1$，故为主极化。两组提升均与反演相容，因而 $\Theta$ 对称。这里用到[线丛下降和交换子配对](https://www.math.ru.nl/~bmoonen/BookAV/ThetaGr.pdf#page=4)。

记 $C=f(E\times0)$，$B_1=f(0\times A_1)$。限制到两因子的核分别为 $H$ 和 $i(H)$，两者关于 $\Theta$ 正交。交群为
$$
              C\cap B_1\simeq H^\perp/H,\qquad
                      |C\cap B_1|=D^2.                            \tag{3}
$$
确实，$f(T,0)=f(0,W)$ 当且仅当 $T=u+R$、$W=i(u)$，其中 $u\in H^\perp$、$R\in H$。限制极化的正交性来自 $f^*\Theta$ 的外积分解。若 $r=M$，则 $Y$ 恰为两个商的直积。若 $r<M$，则这两个子簇有非平凡的公共点。

## 2. 仍能得到四次幂的全部截面

令 $V_X=H^0(X,\mathcal L^4)$。将 $s\in V_X$ 拉回到 $Z$，在第一因子按 $H$ 平移求和。所得截面在 $K$ 的两组提升下均不变，可以下降到 $Y$，记为 $\mathcal T_H(s)$。则
$$
                  \mathcal T_H: V_X\overset{\sim}\longrightarrow
                                H^0(Y,\Theta^4).                   \tag{4}
$$
若和为零，对每个 $u\in E[M]$ 施以 $(u,-i(u))$ 的核作用。原拉回截面不变，求和的每项则乘以相应的 $H$ 字符。由配对的完美性和 $(4,M)=1$，所得字符遍历 $H$ 的全部字符。这些加权和同时为零意味着拉回截面为零，因为 $p\nmid r$。所以映射单射。两端维数都是 $4^m$。这个论证不要求 $H^\perp=H$。

在每个 $E$ 上取四个截面 $g_U(2z)$，$U\in E[2]$，用有理标架写成 $2y$ 及 $(x-e)^2-f'(e)$，后者的 $f$ 指短方程右端，$e$ 走过三根。由[乘积空间的基](orthogonal-trace.md)，全体 $4^m$ 个乘积是一组基。用 (4) 送到 $Y$，令 $\Phi_H(T,W)$ 是用这些截面得到的射影坐标，输入在 $Z$ 上。由[丰沛线丛幂的嵌入定理](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf#page=16)，$\Theta^4$ 极丰沛。因此坐标不全为零且
$$
      \boxed{\quad\Phi_H(T,W)=\Phi_H(T',W')
                \iff (T-T',W-W')\in K.\quad}                       \tag{5}
$$
特别地，$Q\in H$ 当且仅当 $\Phi_H(Q,0)=\Phi_H(O,0)$。这里比较的是两行向量的全部二阶子式。

## 3. 两类输入均可用普通网计算

若 $r\le 4$ 直接试算。取 $P$ 的复代表 $z_0$ 使 $rz_0\in2\Lambda$，用[周期标架](theta-jets.md)。相应的 $g$ 既以 $rz_0$ 为周期，也以 $Mz_0$ 为周期。沿第一因子的平移与 (2) 的提升一致，因为在 $L^r$ 上它固定了核截面，在 $L^M$ 上取其 $D$ 次幂。对 $W$ 选 $a^tw=0$ 的代表。用 $T$ 的代表 $t$，坐标为
$$
       \left(\sum_{j=0}^{M-1}
         \prod_{i=1}^m g_{U_i}(2a_i j z_0+2a_i t+2w_i)
       \right)_{U\in E[2]^m}.                                    \tag{6}
$$
相对于 (4)，求和次数增加的因子 $D$ 为单位。外积的二次标架中 $t$ 与 $w$ 的交叉项为零。式 (6) 对所有 $U$ 同时成立，这里不限制 $\sum_i[a_i]U_i$。使用的四个基截面已经在同一个 $L^4$ 上，无需为不同的 $U$ 单独选择线丛识别。可将 $P$ 作为 $r$ 扭点提升再约化，原点与二扭点的平移标架均在[核多项式的约化证明](kernel-oracle.md)中处理。

**第一类。** 对 $W=0$，$T\ne O,\pm P$，用[核多项式式 (2) 至 (5)](kernel-oracle.md)中的 $\gamma, D(T), B_{U_i}$，原样计算全部 $F_U(T)$。其中 $D(T)$ 表示网的幂底，和整数 $D$ 分开。因 $Mz_0$ 仍为周期，有 $\gamma=g(z_0)^{-M}$，公式的分母仍为单位。整个向量与 (6) 相差相同的非零标量。若输入的 $T$ 是二扭点，可把它加上 $P$，因差在 $H$ 中，坐标不变。$T=O,\pm P$ 的成员结论已知。

**第二类。** 对于整数列 $u$ 满足 $a^tu=0$，取 $T=O$、$W=uP$，用一元除法多项式记
$$
 \begin{aligned}
  B_O(v)&=\psi_{2v}(P),\\
  B_{(e,0)}(v)&=\big((x(P)-e)\psi_v(P)^2
           -\psi_{v+1}(P)\psi_{v-1}(P)\big)^2-(3e^2+A)\psi_v(P)^4 .
 \end{aligned}
$$
则 (6) 的坐标由下列和给出
$$
       S_U(u)=\sum_{j=0}^{M-1}\gamma^{-4j^2}
                                 \prod_i B_{U_i}(a_i j+u_i).      \tag{7}
$$
因为 $\sum_i(a_i j+u_i)^2=Mj^2+\|u\|^2$，省略的是共同非零因子 $g(z_0)^{4\|u\|^2}$。$u=0$ 即给出原点坐标。

**费用。** 采用[短向量构造](order-reflection.md)得到 $m=O(\sqrt b)$，各 $a_i$ 只有一个非零短数位。只需 $2^{O(\sqrt b)}$ 个短 $u$。试除小阶阈值后，所有点列冲突、壳权、共同二次分支、普通角下标及变基补偿均按[核多项式第 5 节](kernel-oracle.md)处理。这里只需要 $P$ 的真实阶超过短列避碰用的阈值，超过 $2^{O(\sqrt b)}$ 时 $q$ 也足够提供全部插值节点。否则先枚举小阶及其子群。若 $M$ 大于 $4q$，可先与 Schoof 所得的群阶取最大公因数做成员判定，原来的阶相等问题直接回答否。二扭点用秩六分裂代数，比较全部坐标是否为零或全部二阶子式是否为零，只须读出该代数的基坐标。所有尝试次数及坐标数都是 $2^{O(\sqrt b)}$，故 (1) 成立。

## 4. 不给消去数的成员判定

给定 $E,P,Q$ 时用 Schoof 计算群阶 $N$，写成二幂、特征幂及其余奇数三块。对每块同乘其余两块的乘积作投影。二幂上逐位处理，特征主分量用[斜率和的加性](kernel-primary.md)逐位处理。这两项只需多项式时间。剩下的奇数部分直接用 (5)，不需要先求真实阶。各块的真实阶两两互素，故分别有解当且仅当原群有解。这给出特征至少五时无子群承诺的成员判定候选常数 $2$。不保证输出见证。

若给定的正整数 $M'$ 只保证消去 $P$，先验 $[M']Q=O$。失败便无解。再把 $M'$ 与群阶取最大公因数，所得数仍同时消去这两点。其二幂、特征幂与余下奇数的三个投影是否可解合起来就是原判定。若给出一份消去数的分块，且不同块互素，同样可逐块检查。这时 (1) 的指数只需取最大块的位长。对不互素的块，逐块独立检查一般不足以给出同一解，不能沿用这一推论。

例如在一个有 $9$ 阶点 $P$ 的群中，取 $Q=P+R$，其中 $R$ 是不属于 $\langle P\rangle$ 的 $3$ 阶点。对分块 $9=3\cdot3$，两次相同投影都看到 $[3]Q=[3]P$，却没有整数 $i$ 使 $[i]P=Q$。保留整个 $M=9$ 的射影判据就不会丢失 $R$。这种例子可以在 $\mathbb F_{73}$ 上的 $y^2=x^3+2$ 中取 $P=(1,21)$、$R=[3](5,28)$ 得到，见[二维扭点的检验](../../../../experiments/ec-dlog/research/test_joint_membership.py)。
