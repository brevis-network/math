# 几乎所有素域和素数平方域上的大约数

前一份[光滑部分计数](smooth-part.md)用不超过 $\sqrt q$ 的约数，给出每个大有限域上的计数。本页允许约数超过 $\sqrt q$，甚至接近 $q$。代价是排除少数域。两个结果都只改进通过检查的曲线，不能降低所有输入的最坏时间常数。

## 1. 结论及算法

令 $n=3+\lceil\log_2 q\rceil$，$u=\lceil\log_2 n\rceil$，$X=\sqrt{n\log_2 n}$。固定
$$
  3/7\le\alpha\le1/2,\qquad 1/2<\rho\le1,\qquad
  \gamma>0,\qquad J\in\{1,2\}.
$$
可取 $\alpha,\rho$ 有理、$\gamma$ 为正有理数的正整数次根。取定整数 $C\ge64(1+1/\gamma)$。定义
$$
 h=\lfloor\gamma n^\alpha u^{1-\alpha}\rfloor,\quad Y=2^h,\quad
 B=2^{\max(0,\lfloor\rho n-2C n^{1-\alpha/3}u^{\alpha/3}\rfloor)}.
$$
计算 $N=\#E(\mathbb F_q)$。取 $N$ 中所有满足 $l\le Y^J$ 且 $l-1$ 为 $Y$ 光滑的素因子 $l$，按重数相乘为 $A_J(N)$。检查 $A_J(N)\ge B$。对固定参数，上述取整可用有理数运算和整数比较完成。

为陈述计数，$q\in[U,2U]$，以下 $\log$ 表示自然对数。令
$$
 L=\log U,\qquad V=L^\alpha(\log L)^{1-\alpha},\quad
 S=L^{1-\alpha}(\log L)^\alpha,\quad W=L^{1-\alpha/3}(\log L)^{\alpha/3}.
$$
有 $VS=L\log L$，$W^3=L^2 S$。以 $\mathcal S_J(q)$ 表示通过检查的普通迹集合，以 $\mathcal E_J(q)$ 表示相应的 $\mathbb F_q$ 同构类集合。普通迹指 $t^2<4q$ 且 $p\nmid t$，其中 $p$ 是特征，$N=q+1-t$。

**计数定理。** 分别令 $a=1,2$。在 $[U,2U]$ 内形如 $q=p^a$ 的域大小中，除去至多 $O(U^{1/a}\exp(-S/(\log L)^{1/3}))$ 个例外，有
$$
 \boxed{\begin{aligned}
 |\mathcal S_J(q)|&=\sqrt q\,\exp\big(-(\kappa+o(1))S\big),\\
 |\mathcal E_J(q)|&=q\,\exp\big(-(\kappa+o(1))S\big),\\
 \kappa&=\frac{\rho(1-\alpha)}{J\gamma}.
 \end{aligned}}                                                         \tag{1}
$$
下界单独成立时可把例外数减至 $O(U^{1/a}\exp(-10S))$。这里不使用 RH、GRH 或素数前驱的分布猜想。例外比例相对于各自的素数或素数平方均趋于零。没有推出同一域上全部曲线中的固定正比例。

**通过检查后的经典确定性位时间。** [光滑部分第 2 节](smooth-part.md)给出 $Yn^{O(1)}$ 时间和多项式工作位的分解检查。入选的各个素因子最多 $Jh+1$ 位，余下的块至多 $(1-\rho)n+2C n^{1-\alpha/3}u^{\alpha/3}+O(1)$ 位。用[消去数分块](cyclotomic-blocks.md#2-核算任意消去数及非互素的情况)，对任意两点求最小非负解或判无解。下列时间结论对每个通过检查的输入都成立，包含计数定理中的例外域。

* 当 $\alpha=1/2$ 时，$\log_2 T\le(\max\{\gamma,\sqrt{12(1-\rho)}\}+o(1))X$，工作位 $2^{O(\sqrt n)}$。此时 $S=(\log 2+o(1))X$。例如 $\gamma=2,\rho=2/3,J=2$ 给出 $c\le2$，通过的普通同构类数为 $q\,2^{-(1/12+o(1))X}$。
* 当 $\rho=1,\alpha=3/7$ 时，用原稿的[多项式工作位推论](../paper/orders.tex)即可。每块 $b=O(W)$ 位，故 $\sqrt{b\log b}=O(V)$。总时间为 $\exp(O(V))$，工作位为 $n^{O(1)}$。换言之，在这些曲线上 $\log_2 T=o(X)$。取 $\gamma=1,J=2$，(1) 的 $\kappa=2/7$。

上述两项只用曲线、有限域和给定点。$U$、下文的短区间和均方估计仅供证明曲线数使用。未通过时可退回[一般上界](joint-windows.md)。若要保持该上界的主常数，可令 $\alpha<1/2$ 或 $\gamma\le\sqrt{12}$。

## 2. 选取大约数

取整个 $[U,2U]$ 中最小的 $h$ 为 $h_0$，$Y_0=2^{h_0}$。则
$$
 \log Y_0=\gamma V(1+O(1/\log L)),\qquad
 \log B=\rho L-2CW+O(W/\log L).
$$
在 $Y_0$ 下取[前一份计数第 4 节](smooth-part.md#4-可用素数的倒数和)的素数段，不必删去特征。记这些素数为 $\mathcal A$。只用到
$$
 \log l=J\gamma V(1+O(1/\log L))\quad(l\in\mathcal A),\qquad
 H_0=\sum_{l\in\mathcal A}1/l\gg(\log L)^{-2}.                            \tag{2}
$$
其中 $J=1$ 来自素数定理，$J=2$ 用 [Bombieri–Vinogradov 定理](https://kskedlaya.org/18.785/bombieri.pdf#page=1)。令独立样本取值 $l$ 的概率为 $1/(lH_0)$。设 $\mu$ 为 $\log l$ 的期望，取
$$
              k=\lfloor(\rho L-CW)/\mu\rfloor
                  \sim\frac{\rho L}{J\gamma V}.
$$
$k$ 个样本的对数和方差 $O(kV^2)=O(LV)=o(W^2)$。最后一步只要求 $\alpha<3/5$。且 $V=o(W)$，故由切比雪夫不等式，以 $1-o(1)$ 的概率其乘积 $D$ 满足
$$
    \rho L-\tfrac54 CW\le\log D\le\rho L-\tfrac34 CW .                    \tag{3}
$$
重复抽到同一素数的概率至多 $\binom k2/(H_0\min\mathcal A)=o(1)$。不同的平方自由乘积恰有 $k!$ 种排序，故满足 (3) 的不同乘积的倒数和至少 $(1-o(1))H_0^k/k!$。由 $\log k=(1-\alpha)\log L+O(\log\log L)$，这至少为 $\exp(-(\kappa+o(1))S)$。分到 $O(L)$ 个二进段，可选 $[A,2A)$ 及其中这些不同乘积组成的集合 $\mathcal D$，使
$$
 H=\sum_{D\in\mathcal D}1/D\ge\exp(-(\kappa+o(1))S),\qquad
 A=U^{\rho+o(1)},\qquad R=U/A,\qquad \log R\ge CW/2 .                     \tag{4}
$$
这里可取 $A$ 为二的整数次幂。对所有 $q\in[U,2U]$，各 $D\in\mathcal D$ 均大于相应的 $B$。

## 3. 自由因子的估计

写
$$
 P(t)=\sum_{D\in\mathcal D}D^{-1-it},\qquad
 Q(t)=\sum_{R/4<r\le4R}r^{-1-it},\qquad I(t)=\int_{R/4}^{4R}v^{-1-it}\,dv .
$$
这里 $r$ 是自由整数，可以有任意大的素因子。令 $\theta=(1/2+\rho)/2$，$T_0=U^\theta$。本节证明
$$
       \sup_{|t|\le T_0}|Q(t)-I(t)|
         \ll \exp\left(-\frac{(\log R)^3}{200 L^2}\right).                 \tag{5}
$$
当 $|t|\le\sqrt R$，分段作和与积分的比较，端点和导数积分给出 $O((1+|t|)/R)$。其余按共轭只处理 $t>\sqrt R$，此时 $I(t)=O(1/t)$。把和拆为四段 $(M,2M]$，$M=R/4,R/2,R,2R$，改用整数 $m=\lfloor M\rfloor$，至多带来每段 $O(1/R)$ 的误差。

若 $t\le m$，相邻相位差 $t\log(1+1/j)$ 单调，介于 $t/(3m)$ 与一之间。用
$$
 j^{-it}=\frac{j^{-it}-(j+1)^{-it}}{1-\exp(-it\log(1+1/j))}
$$
作分部求和，得任意前缀的无权和为 $O(m/t)$。分母倒数的实部是常数，虚部单调且绝对值 $O(m/t)$。加上 $1/j$ 权后为 $O(1/t)$。

若 $t\ge m$，用 [Ford 定理 2](https://arxiv.org/pdf/1910.08209#page=4)的无平移情况。原定理可令平移参数趋于零。对任意前缀，无权和的绝对值至多
$$
     9.463\,m\exp\left(-\frac{(\log m)^3}{133.66(\log t)^2}\right).
$$
再作分部求和去掉右边的 $m$ 因子。由于 $\log m=\log R+O(1)$，$\log t\le L$，$\log R\le L$，合并上述估计得到 (5)。

另一方面，直接展开平方，利用 $|\log(D/D')|\ge |D-D'|/(2A)$，得到
$$
     \int_{-T_0}^{T_0}|P(t)|^2\,dt
       \ll H(T_0/A+\log(2A))\ll H L.                                    \tag{6}
$$
对角项用 $\sum 1/D^2\le H/A$。其余对每个 $D$ 固定，内层求和至多常数倍的 $\sum_{1\le j\le 2A}1/j$。这里 $T_0/A=o(1)$ 正是 $\rho>1/2$ 的用途。

## 4. 从均方到 Hasse 区间

固定非负光滑函数 $\psi$，支撑在 $(1,2)$ 且积分为一。取 $\eta=1/(32\sqrt U)$，定义
$$
 F(z)=\frac1\eta\sum_{D\in\mathcal D}\frac1D
       \sum_{R/4<r\le4R}\frac1r\,
       \psi\!\left(\frac{\log(Dr)-z}{\eta}\right).
$$
将内和改为对 $dv/v$ 的积分，得 $G(z)$。在 $\log U\le z\le\log(2U)+\eta$ 上，积分覆盖 $\psi$ 的全部支撑，故 $G(z)=H$。记 $\widehat\psi(t)=\int\psi(x)e^{-itx}\,dx$。对 $z$ 作 Fourier 变换，Plancherel 等式给出
$$
 \int_{\mathbb R}|F-G|^2\,dz
  =\frac1{2\pi}\int_{\mathbb R}
    |\widehat\psi(-\eta t)|^2 |P(t)|^2|Q(t)-I(t)|^2\,dt .
$$
在 $|t|\le T_0$ 用 (5)、(6)。其余部分用 $|P|\le H$，$|Q|+|I|\ll1$ 及分部积分 $b$ 次。取足够大的固定整数 $b$ 使 $\theta-2b(\theta-1/2)<-1$，则 $\eta^{-2b}T_0^{1-2b}\ll U^{-1}$。由 (4) 和 $W^3=L^2 S$，
$$
 \int_{\mathbb R}|F-G|^2\,dz
     \ll H L\exp(-C^3 S/800)+H^2 U^{-1}.
$$
因此上述 $G=H$ 区间内使 $F(z)<H/2$ 的坏点总长度至多 $O(\exp(-10S))$。这里用 $C^3/800>\kappa+11$ 和 $S=o(L)$。不需限制所选 $\mathcal D$ 中各约数之间的公因子。

对 $q\in[U,2U]$，考察
$$
                  \log q\le z\le\log q+\eta/4 .
$$
若包含一个好点，所有非零求和项的 $N=Dr$ 均在 $q+2<N<q+1+\sqrt q/2$ 内，因为 $q e^\eta<N\le q e^{9\eta/4}$ 且 $q\le2U$。每项权重 $O(U^{-1/2})$，故带重数有 $\gg H\sqrt U$ 对。给定 $N$，其在 $\mathcal A$ 内的不同素因子个数 $O(L/V)$，所以重数至多 $2^{O(L/V)}=\exp(o(S))$。各个不同 $N$ 均满足 $A_J(N)\ge B$。当 $q=p,p^2$ 时，$0<N-q-1<\sqrt q/2<p$，自动给出普通迹。

所有坏的 $q$ 对应的整段均在坏点集合中。对素数平方，这些段两两不交。对素数，每点至多被 $O(\sqrt U)$ 段覆盖。这就分别给出 $O(\sqrt U\exp(-10S))$ 和 $O(U\exp(-10S))$ 个可能失败的域。由 (4) 得到 (1) 第一行的下界。

## 5. 上界与同构类

令 $Y_1$ 为 $[U,2U]$ 上最大的 $Y$，$B_0$ 为最小的 $B$。对每个通过检查的 $N$，某个约数 $D\ge B_0$ 的所有素因子都不超过 $Y_1^J$。这里只计整个 $[U/2,3U]$ 内可能的 $N$。对 $\sigma>0$ 使用 Rankin 界可得其总数至多
$$
      3U B_0^{-\sigma}\prod_{l\le Y_1^J,\ l\text{ 素数}}
                (1-l^{-1+\sigma})^{-1}.
$$
取 $\sigma=((1-\alpha)\log L-4\log\log L)/(J\log Y_1)$，则乘积的对数为 $O(L^{1-\alpha}/(\log L)^3)$。且
$$
 \sigma\log B_0=
       \kappa S+O(S\log\log L/\log L)+O(SW/L)
       =\kappa S+o\big(S/(\log L)^{1/3}\big).
$$
每个 $N$ 仅落在 $O(\sqrt U)$ 个素数域和 $O(1)$ 个素数平方域的 Hasse 区间内。分别按 $a=1,2$ 求和再应用 Markov 不等式，超过 $\sqrt U\exp(-\kappa S+2S/(\log L)^{1/3})$ 的域的数量在定理所述例外界内。于是 (1) 第一行成立。按[前一份计数第 6 节](smooth-part.md#6-从群阶到普通曲线同构类)的 Schoof 和 Lenstra 类数界，取下界时最多去掉两个普通迹，且所有用到的下界迹均满足 $|t|<\sqrt q/2$。上下界中对数因子的影响都是 $\exp(o(S))$，故得到 (1) 第二行。

对于固定的 $1/2<\rho<1$，若取 $\alpha=1/2$，也可把门槛降到[前一份计数](smooth-part.md)的 $2^{\lfloor\rho n-2n/u\rfloor}$。原下界仍成立，上界中的 $\sigma\log B_0$ 只多 $O(S/\log L)$ 的误差。由此两份计数的检查可以用同一套参数。

## 6. 参数临界点与范围

对 $\rho=1$，本证明把 $\log R$ 取在 $W$ 的量级，使 (5) 的指数足以抵消 $H$ 的损失。原稿对这一块的时间对数为 $O(\sqrt{W\log W})$。与 $V$ 比较，$\sqrt{W\log W}/V$ 的 $L$ 次数是 $1/2-7\alpha/6$，对数次数为 $7\alpha/6-1/2$，所以该选参在 $\alpha=3/7$ 刚好平衡。这项计算只针对本页的上界。

若额外采用[素数前驱 PD(1) 预印本](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf#page=3)定理 1.1，则 (2) 对任意固定正整数 $J$ 成立，后面推导保持不变。取实际检查 $J=u$，按固定 $J$ 的包含关系逐一应用 (1)，可得在相对比例趋于一的两类域上，至少有 $q\exp(-o(S))$ 个通过的普通同构类。这里可对每个 $\varepsilon>0$ 先固定足够大的 $J$ 推出 $q\exp(-\varepsilon S)$ 下界，再取缓慢递增的整数列作对角化。不需要预印本提供随 $J$ 一致的误差。主定理不调用此结果。

所得时间上界仍以原稿的消去数推论或联合窗口算法为前提。新证明的均方部分只涉及整数短区间的计数。没有从密度为一的域推出逐域保证，也没有给接近 $q$ 的素数群阶一个新算法。

## 7. 小规模核对

运行 `python3 -B research/test_short_intervals.py` 重现[检验记录](../../../../experiments/ec-dlog/research/test_short_intervals.log)。有理数部分检查 455 组指数，整数部分对三个二进区间中的乘积直接检查重数和转移区间。变换部分另取一个支撑在 $[1,2]$ 的三角形密度，在 248 个分段上独立积分 $F-G$ 乘复指数，核对六个频率下的变换等式。三角形密度仅用于有限恒等式，没有用它代替证明中的光滑截断。数值核对也没有验证渐近估计。
