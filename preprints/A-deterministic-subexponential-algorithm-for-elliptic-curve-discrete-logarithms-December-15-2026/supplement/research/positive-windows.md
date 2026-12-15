# 正权高斯和表示整数半轴时需要多少项

考虑把[联合窗口](joint-windows.md)中的带符号求积换成实的正权高斯和，允许每组保留任意多个辅助整数，也允许任意跨轴二次型。本文只对**逐点、无相消**的逼近给出限制。设 $X=\sqrt{n\log_2 n}$、$d\sim t\sqrt{n/\log_2 n}$、$\log L=\Theta(X)$。若每组的辅助变量数为 $O(\sqrt n)$，且在 $[-L,L]^d$ 整数点上以误差 $2^{-n}$ 逼近非负正交象限，则组数至少为
$$
                  n^{(3/4-o(1))d}.                              \tag{1}
$$
作为比较，带相消的现有算法的尺度组数是 $n^{(1/2+o(1))d}$。这里既没有限制所用系数的位长，也不需要[局部解析模型](global-windows.md)中的复延拓条件。只要在所给格和相加之后正确的算法不在此模型内。

## 1. 先看精确的最小值判据

设 $L,d,N$ 为正整数，$r$ 为非负整数。对 $1\le j\le N$，取实二次或更低次多项式 $F_j(x,z)$，其中 $x\in\mathbb Z^d$，$z\in\mathbb Z^{r_j}$，$r_j\le r$。设对整个整数盒 $[-L,L]^d$ 及全部整数 $z$ 都有 $F_j(x,z)\ge0$，且
$$
       x_i\ge0\ (1\le i\le d) \iff
           \exists j,z\quad F_j(x,z)=0 .                         \tag{2}
$$
则
$$
                  N2^r\ge(1+\lfloor L/6\rfloor)^d.               \tag{3}
$$

**二次外推。** 对任意二次或更低次多项式 $f$，任意 $k\ge0$，
$$
 f(-k)=(k+1)(2k+1)f(0)+k(2k+1)f(1)-4k(k+1)f(1/2).               \tag{4}
$$
特别地，若 $f(0),f(1)\le E$ 且 $f(1/2)\ge0$，则 $f(-k)\le(2k+1)^2E$。取 $f(u)=(2u-1)^2$ 可取等号。

**证明 (3)。** 在 $[0,L/3]^d$ 中只取所有坐标均为偶数的点。给每一点任选一个见证，记录 $j$ 与 $z\bmod2$。若 $x\ne y$ 得到同一标记，相应见证记作 $z,w$。交换两点使 $D=\|x-y\|_\infty=y_i-x_i$ 对某个 $i$ 成立。取 $k=\lfloor x_i/D\rfloor+1$。点 $x+k(x-y)$ 的第 $i$ 坐标为负，且 $kD\le x_i+D\le 2L/3$，故整个点仍在大盒内。令
$$
 f(u)=F_j(x+u(y-x),z+u(w-z)).
$$
两端值都为零。中点是整数点，故由 (4) 得 $f(-k)\le0$。这给负坐标点一个零值见证，与 (2) 矛盾。标记必须各不相同，计数即得 (3)。同一证明也允许另加整仿射等式，条件是两个见证所在的直线上这些等式始终成立。

## 2. 高斯质量与最小指数的比较

对 $r'$ 阶实对称正定矩阵 $A$，写 $Q(z)=z^\top A z$。对任意实平移 $v$，令
$$
 \theta_v=\sum_{z\in\mathbb Z^{r'}} e^{-Q(z-v)},\qquad
 m=\min_{z\in\mathbb Z^{r'}} Q(z-v).
$$
有统一的两侧界
$$
       e^{-m}\theta_0\le \theta_v\le 2^{r'} e^{-m}\theta_0.       \tag{5}
$$
选最小点 $w$，把 $w\pm u$ 两项作算术几何平均，再对全部 $u$ 求和，得下界。对上界，在每个奇偶类中另取类内最小点 $w'$。同类的任一点 $z$ 满足
$$
 2Q(z-v)\ge Q(z-v)+Q(w'-v)
  =2Q((z+w')/2-v)+2Q((z-w')/2)\ge2m+2Q((z-w')/2).
$$
在类中 $(z-w')/2$ 取遍整格，每类至多贡献 $e^{-m}\theta_0$。零维时 (5) 也成立。

## 3. 逐点逼近

取常数 $a_j>0$。现另要求每个 $F_j$ 在辅助变量 $z$ 上的二次部分正定，对 $x$ 的依赖任意，总次数至多二。可有常数项、一次项和交叉项。写
$$
   S(x)=\sum_{j=1}^N S_j(x),\qquad
   S_j(x)=a_j\sum_{z\in\mathbb Z^{r_j}} e^{-F_j(x,z)}.
$$
不要求 $F_j$ 本身非负。设对所有 $x\in[-L,L]^d\cap\mathbb Z^d$ 有
$$
 S(x)\le U,\qquad S(x)\ge m_+\ \text{若全部坐标非负},\qquad
 S(x)\le\epsilon\ \text{若有负坐标},
 \qquad 0<\epsilon<m_+\le U.
$$

**定理。** 对每个 $1\le k<L$，只要
$$
 (2k+1)^2\log\frac{2^rNU}{m_+}<\log\frac U\epsilon,             \tag{6}
$$
则
$$
 \boxed{\quad N2^r\ \ge\
 \left(1+\left\lfloor
 \frac{\log((L/(k+1)+2k)/(1+2k))}{\log(1+1/k)}
       \right\rfloor\right)^d.\quad}                           \tag{7}
$$
此处对数可统一取自然对数。定理只要求每组本身为正，包括各个辅助下标项。若有复相位，也可将指数前的系数换成绝对值并对所得正和直接检验这三个假设。

**证明。** 对第 $j$ 组关于 $z$ 配方。令 $\theta_{j,0}$ 为其未平移、无常数项的高斯质量，定义
$$
 G_j(x,z)=F_j(x,z)+\log\frac{U}{a_j\theta_{j,0}},\qquad
 h_j(x)=\min_z G_j(x,z).
$$
由 (5) 得
$$
             e^{-h_j(x)}\le S_j(x)/U\le2^r e^{-h_j(x)}.
$$
因此盒内全部 $G_j(x,z)\ge0$。在负侧，全部 $G_j(x,z)\ge\log(U/\epsilon)$。在正侧，必有某个组贡献至少 $m_+/N$，取其一个最小点，便有
$$
                 G_j(x,z)\le E=\log(2^rNU/m_+).
$$

取 $x_0=1$，$x_{i+1}$ 为严格大于 $(1+1/k)x_i$ 的最小奇整数。只保留不超过 $L/(k+1)$ 的项。因
$$
 x_{i+1}+2k\le(1+1/k)(x_i+2k),
$$
至少保留式 (7) 括号内那么多项。在这些奇数的 $d$ 重直积上按上一段标记 $j$ 和 $z\bmod2$。若两点标记相同，可交换使某个 $y_i>x_i$，故 $(k+1)x_i-ky_i<0$。外推点 $(k+1)x-ky$ 在大盒内。两点的中点及见证中点都是整数。沿见证连线对 $G_j$ 应用 (4)，外推点有一个指数至多为 $(2k+1)^2E$，与 (6) 及负侧下界矛盾。这证明了 (7)。

**渐近代入。** 取 $\epsilon=2^{-n}, U=1+\epsilon,m_+=1-\epsilon$。若 $N\ge n^d$ 则 (1) 直接成立。其余情况有 $\log(2^rNU/m_+)=O(X)$。取
$$
 k=\left\lfloor n^{1/4}/\sqrt{\log_2 n}\right\rfloor.
$$
则 $k^2 X=o(n)$，故 (6) 成立。式 (7) 中的单轴点数为 $\Theta(k\log L)=\Theta(n^{3/4})$。因为 $r=o(d\log n)$，得到 (1)。若仅有 $\log L=\Theta(\sqrt n)$，单轴点数损失至多对数因子，(1) 的主指数仍然成立。若 $\epsilon=2^{-\gamma n}$ 且 $\gamma>0$ 固定，结论也不变。

## 4. 核验与用途

[Lean 源码](../../../../lean/ec-dlog/research/PositiveWindows.lean)检查了二次外推恒等式及其界、两种高斯比较中的代数不等式、整数盒和奇偶条件、标记无碰撞与计数。无穷求和、格上的极小值存在性、渐近选择和模型归约仍是手写证明。[11 项报告](../../../../lean/ec-dlog/research/PositiveWindows.log)与全量审计使用同一版本。运行 `python3 -B research/test_positive_windows.py` 可重算[有限检查](../../../../experiments/ec-dlog/research/test_positive_windows.log)，包括 41,154 次有理外推和 39,204 次带平移的范数比较。

式 (3) 排除了用很少辅助整数和少数组，把所有半轴条件直接换成各组共同的最小二次型等式。式 (1) 排除了在该正权模型内达到 $v\le3/8$ 的逐点公式。反射、带符号壳权及复数抵消仍可使用。这两项限制都不给一般椭圆曲线离散对数作下界。
