# 多个 Fermat 曲线端点共用一次开根

取奇特征 $p$，$k=p^r$，$D=k+1$，常数域 $F$ 为有限域。允许先添入 $\mathbb F_{k^2}$。给定 $l$ 对非零端点
$$
          u_i^D+v_i^D=1\quad (1\le i\le l)
$$
均在 $F$ 上。本页构造一个自变量 $S$ 和**一个**首一方程
$$
                       W^D=A(S)
$$
使所有端点可同时连接到 $v=0$。所需系数次数、构造代价中有关 $k$ 的因子均为 $k^{O(l)}$。这里的技巧是利用 $D=p^r+1$ 的 Hermitian 型，把若干对角形式的共同值化为一组加性多项式。与[特征三的同时提升](ternary.md)不同，本页连接的是 Fermat 曲线上的有限多组点，允许最后留下一个根。

## 1. 构造

令 $a_i^*=1/v_i,\ b_i^*=u_i/v_i,\ h_i=a_i^*-b_i^*$。则
$$
             (a_i^*)^D-(b_i^*)^D=1,\qquad h_i\ne0.
$$
写 $a_i=h_i(x_i+1)/2,\ b_i=h_i(x_i-1)/2$。直接展开有
$$
 a_i^D-b_i^D=\tfrac12 h_i^D(x_i^k+x_i),\qquad
 c_i=2/h_i^D,\qquad x_i^*=(a_i^*+b_i^*)/h_i .
$$
于是 $(x_i^*)^k+x_i^*=c_i$。只须让 $x_i^k+x_i=c_i f$ 共享一个 $f$。

记 $\sigma$ 为 $F$ 上的 $k$ 次幂自同构，$d$ 为 $c_i$ 在 $\mathbb F_k$ 上的线性秩，$1\le d\le l$。找一个首项系数和一次项系数都不为零的线性化多项式
$$
                L(Z)=\sum_{j=0}^d a_j Z^{k^j}
$$
以及常数项为零的线性化多项式 $G_i$，满足
$$
                  G_i(Z)^k+G_i(Z)=c_i L(Z).                       \tag{1}
$$
若 $G_i=\sum_{j<d}g_{ij}Z^{k^j}$，依次取 $g_{i0}=c_i a_0$ 和
$g_{ij}=c_i a_j-g_{i,j-1}^k$，最后的条件等价于
$$
            \sum_{j=0}^d(-1)^j\sigma^{-j}(c_i)\,\sigma^{-j}(a_j)=0.
                                                                    \tag{2}
$$
把 $(-1)^j\sigma^{-j}(a_j)$ 作为未知量。系数矩阵的前 $d$ 列和后 $d$ 列分别有秩 $d$。确实，若 $d$ 列连续的负向 Frobenius 幂有非零关系，给所有等式施以同一次 $\sigma$ 的幂使幂次成为 $0,\ldots,d-1$。所得非零多项式次数至多 $k^{d-1}$，却在 $c_i$ 张成的 $k^d$ 元集合上为零。矛盾。所有行的秩不超过 $d$，故存在所求解，两端系数都非零。实际可直接逐步增加列数，至首次相关即得到 $d$。

**所需参数根已在常数域中。** 任取代数闭包中 $L(\beta)=1$ 的根。每个 $G_i(\beta)$ 都与 $x_i^*$ 相差一个满足 $z^k+z=0$ 的数，故在 $F$ 内。取 $d$ 个独立 $c_i$ 的行。由递推，列 $(g_{ij})_i$ 是 $c_i,c_i^k,\ldots,c_i^{k^j}$ 各列的上三角组合，最后一项系数 $(-1)^j a_0^{k^j}\ne0$。故这 $d$ 行的 $g$ 矩阵可逆。于是从 $G_i(\beta)$ 线性解出 $\beta,\ldots,\beta^{k^{d-1}}$，特别地 $\beta\in F$。求根可直接在 $F$ 上作素域线性代数，因 $L$ 是加性多项式。

现取
$$
 f(S)=L(\beta S^D),\qquad x_i(S)=x_i^*-G_i(\beta)+G_i(\beta S^D),
       \qquad A(S)=f(S)/S^D.
$$
由 (1) 及常数项，$x_i(S)^k+x_i(S)=c_i f(S)$，故 $a_i^D-b_i^D=f(S)$。有 $A(0)=a_0\beta\ne0,\ A(1)=1$。在 $W^D=A(S)$ 上取
$$
               U_i=b_i/a_i,\qquad V_i=S W/a_i.
$$
于是 $U_i^D+V_i^D=1$。在 $S=1,W=1$ 得到指定端点。在 $S=0$ 时 $x_i(0)^k+x_i(0)=0$，因 $p$ 奇，$x_i(0)$ 既非一也非负一。故 $a_i(0),b_i(0)$ 均非零。每条分支都满足
$$
 V_i(0)=0,\quad U_i(0)^D=1,\quad
            \operatorname{ord}_{S=0}(1-U_i^D)=D.                 \tag{3}
$$
由于 $p\nmid D$，方程在两端均有 $D$ 个互异几何根。即使几个端点相同或 $c_i$ 相关，也没有要求它们独立。

## 2. 多组的度数和分支

在[短关系的参数](ulmer-specialization.md)下，令 $X=\sqrt{n\log_2 n}$，$d_0\asymp\sqrt{n/\log_2 n}$ 表示所需的 Frobenius 块数，$\log_2 D=O(\sqrt X)$。按
$$
          L_0=\max\bigl(1,\lfloor \sqrt n/\lceil\log_2 D\rceil\rfloor\bigr)
$$
个块分为一组，末组可较短。每一组独立应用第 1 节，共用 $S$，分别添入一个 $W_g$。这样每个 $A_g,U_i$ 的有理函数高度和已知分子分母的次数至多 $2^{O(\sqrt n)}$。这里用的是 $D^{O(L_0)}$ 的界。全部方程的秩乘积则满足
$$
 \log_2\left(D^{\lceil d_0/L_0\rceil}\right)
      =O\bigl(\log D+d_0(\log D)^2/\sqrt n\bigr)=O(\sqrt n).       \tag{4}
$$
各组再添入相应 $A_g(0)$ 的一个 $D$ 次根即可得到零端所有根，因为已经含 $\mathbb F_{k^2}$。所需扩域次数由 (4) 控制。每块还可以添入固定个数的首一低次方程，只要两端无重根，秩和分支总数仍为 $2^{O(\sqrt n)}$。这些方程在函数域上不必共同不可约。逐个求根可用[不动代数法](frobenius-digits.md#1-小模型扭曲与共轭)，所需时间与存储在上述界内。

## 3. 与 Legendre 截面的衔接

每个 $\lambda_i(S)=U_i(S)^D$ 都是有理函数，独立于 $W_g$。由 (3)，在 $S=0$ 有 $\lambda_i=1$，且 $1-\lambda_i$ 恰有 $D$ 阶零。曲线 $E_{\lambda_i}$ 的判别式和 $c_4$ 为
$$
                  16\lambda_i^2(1-\lambda_i)^2,\qquad
                  16(1-\lambda_i+\lambda_i^2).
$$
故在零端有乘法约化，方程极小，判别式阶为 $2D$。添入 $\sqrt{-1}$ 后为分裂乘法约化。可取 $x'=(-x-1)/4$、$y'=\sqrt{-1}\,y/8-x'/2$，把零端写为 $y'^2+x'y'=x'^3$。所有零端分支在添入常数后都在 $F[[S]]$ 内。由[分裂乘法约化时的分量群公式](https://math.uchicago.edu/~linus/7370sp20.pdf#page=58)，每个 $F((S))$ 点乘 $2D$ 后都在非奇异约化的子群中。这是[截面式 (6)](ulmer-specialization.md#2-足够多的不动点)选择这一倍数的原因。若原点恰好约化到无穷远点，也允许在平滑群内做平移。

对 $U_i,V_i$ 所用的有理恒等式，代入后在每个函数域分量仍成立。因为 $\lambda_i$ 非常数，$U_i$ 超越于常数域，$1-U_i^D$ 在有理函数域 $F(U_i)$ 中的简单零保证了 $V_i^D=1-U_i^D$ 给出所需的嵌入。$U_i$ 非常数也可直接由 $\lambda_i(0)=1$ 和 $\lambda_i(1)\ne1$ 看出。共同开根只在连接不同的 Frobenius 块时使用，各个端点仍可以任意选择。
