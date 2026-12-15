# 把圆分因子保留为自同态

设 $p\ge5$、$q=p^m$，$E/\mathbb F_q$ 普通，$n=3+\lceil\log_2 q\rceil$，$s=\lceil\sqrt n\rceil$，$X=\sqrt{n\log_2 n}$。假设[小判别式搜索](cm-orders.md)或[导子上升](cm-ascent.md)给出了序 $\mathbb Z[\alpha]\subseteq\operatorname{End} E$ 的整基 $1,\alpha$，判别式 $-D$ 的绝对值至多 $2^{O(s)}$，$p\nmid D$。这里可将经过上升的模型仍记作 $E$。其 Frobenius 满足
$$
                 \pi=u+v\alpha,\qquad
                  \alpha^2-T\alpha+l=0,\qquad T^2-4l=-D .
$$
这些式子要求在自同态环中成立。可按[曲线检验](cm-orders.md#3-只按曲线检验关系)核实，再用相同的核点检验核实第二式。计算 $\eta=\alpha^2-T\alpha+l$ 时度上界可用 $3(l^2+T^2l+l^2)$。候选搜索对真实序必有正确选择。

设 $h\mid m$，$q_0=p^{m/h}$，有二次整数 $\nu$，满足 $\nu^h=\pi$。无需输入 $\nu$。写 $K=\mathbb Q(\pi)$，基本判别式为 $-D_K$。令
$$
   \tau=\begin{cases}
            1/2,&D_K\mid h,\\
            1,&D_K\nmid h.
         \end{cases}
$$
**候选定理。** 在上述条件下，经典确定性最坏时间与空间满足
$$
        \boxed{\log_2 T_{\rm bit}\le
         \left(\sqrt{6\tau\varphi(h)/h}+o(1)\right)X,\qquad
                      S_{\rm work}=2^{O(s)}.}                     \tag{1}
$$
可对所有通过检查的 $h$ 取最好者，$h=1$ 总适用。与[整数圆分块](cyclotomic-blocks.md)相比，时间常数再乘 $1/\sqrt2$。原因是保留每一个因子在虚二次域中的两个坐标，最终比较一次原点的局部参数。没有先把因子乘上它的共轭再用整数倍消去。

## 1. 从迹找根

令 $R_0=2,R_1=z,R_{i+2}=zR_{i+1}-q_0R_i$。按照[整数圆分块第三节](cyclotomic-blocks.md#3-普通的圆分块)的差分二分法，找出 $R_h(z)=t=\pi+\bar\pi$ 的所有整数根，要求 $z^2<4q_0$。一般整数判别式分解不会出现。只在 $D\le2^{O(s)}$ 上试除，得到 $D=f^2D_K$。对每个 $z$，检查 $4q_0-z^2=D_K w^2$，尝试
$$
                   \nu=(z\pm w\sqrt{-D_K})/2 .
$$
在 $K$ 里检验 $\nu^h=\pi$ 即可。若 $K$ 内有满足条件的整数，它的范数必为 $q_0$，且不可能为有理数，所以上述检验完备。下文允许 $\nu$ 在最大序内而不在已找到的子序内。

## 2. 在二次域内分拆

有 $\pi-1=\prod_{d\mid h}\Phi_d(\nu)$。未拆因子的复绝对值满足
$$
              \log |\Phi_d(\nu)|=
                    \tfrac12\varphi(d)\log q_0+O(1).
$$
由 Möbius 乘积及 $|\nu|\ge\sqrt2$ 得到。$D_K\mid h$ 时，对 $D_K\mid d$ 再使用[二次 Gauss 和的构造](cyclotomic-blocks.md#4-用平方根和结式将大块再分为两块)。具体地，取本原 $d$ 次单位根 $\zeta$，令 $b$ 为 $K=\mathbb Q(\sqrt{-b})$ 中的无平方因子正整数，在 $\mathbb Q[Z]/(\Phi_d)$ 构造 $H$ 使 $H(\zeta)=\sqrt{-b}$。定义
$$
    \Phi_d^+(Z)=\gcd(\Phi_d(Z),H(Z)-\sqrt{-b}),\qquad
    \Phi_d^-(Z)=\Phi_d(Z)/\Phi_d^+(Z)
$$
取首一最大公因式。两个多项式分别由 $K$ 上的两组单位根给出，系数均为 $K$ 的整数，且各有 $\varphi(d)/2$ 次。求值 $\Phi_d^\pm(\nu)$ 仍在最大序内。

为使估计在 $q_0$ 较小时也有效，用该笔记式 (8) 的有限 Fourier 估计。对任一组指数 $A$，$|\sum_{a\in A}\zeta^{aj}|\le\sqrt{dj}$ 对 $j\ge1$ 成立。因此
$$
 \left|\log |\Phi_d^\pm(\nu)|-\tfrac14\varphi(d)\log q_0\right|
       \le \sqrt d\sum_{j\ge1} 2^{-j/2}/\sqrt j=O(\sqrt d).
$$
当 $d\mid h$ 但 $D_K\nmid d$，若 $D_K\mid h$，则 $2\varphi(d)\le\varphi(h)$，理由见同一笔记第 4 节。故对得到的每个因子 $\gamma_j$ 有
$$
              \log_2|\gamma_j|\le
            \tfrac12\tau\varphi(h)\log_2 q_0+O(s).                 \tag{2}
$$
所需的圆分多项式、域内最大公因式及代入都在多项式位成本内。可以用子结式或有理线性方程求最大公因式，输入次数至多 $n$、系数位长为多项式，二次域中消元可化为两倍规模的有理运算。因所求首一因子的根均在单位圆上，无论哪一个嵌入，系数模长均至多 $2^d$。

## 3. 清除导子与逐块求解

$\mathbb Z[\alpha]=\mathbb Z+f\mathcal O_K$，且 $p\nmid f$。令 $\lambda_j=f\gamma_j=a_j-b_j\alpha$，于是
$$
               \prod_{j=1}^k\lambda_j=f^k(\pi-1),\qquad
       \log_2\max(1,|a_j|,|b_j|)\le \rho n+O(s),\qquad
                      \rho=\frac{\tau\varphi(h)}{2h}.              \tag{3}
$$
确实在两个复嵌入下，$|\lambda_j|=f|\gamma_j|$。用 $\alpha-\bar\alpha=\sqrt{-D}$ 解出两个整数坐标即可。所用的 $|T|,l,f$ 都至多 $2^{O(s)}$。微分乘积为 $-f^k\ne0$，故每个 $a_j-b_j\delta\ne0$，这里 $\delta$ 是 $\alpha$ 的切向标量。这一步允许乘入整个导子，即使它与群阶有公因子。

若 $\lambda\mu$ 消去当前两点，先对 $\mu P,\mu Q$ 使用 $\lambda$ 解出最小代表 $x$ 和基点阶 $r$。如果无解则拒绝。现在令
$$
                     P'=[r]P,\qquad Q'=Q-[x]P.
$$
$\mu$ 消去 $P',Q'$。任何原解都形如 $x+rj$，故只须在新输入上用余下的因子求解。最小代表与实际阶分别为 $x+rj_0$ 和 $r\operatorname{ord}P'$。单块的定阶若需另算，可把该块的目标换成基点的负数。所有余积都在二次序内按两个坐标计算，再用两个整数倍和一次 $\alpha$ 求值作用在点上。未使用真实阶的整数分解，也不要求块两两互素。

**统一费用。** 在[短自同态的第 4 节](short-endomorphism.md#4-预处理球面网列和费用)中用 $\rho_*=\max(\rho,(\log_2 n)^{-1/2})$，取 $t_*=\sqrt{12/\rho_*}$。这时 $d\sim t_*\sqrt{n/\log_2 n}$，$g=\lceil s/d\rceil\to\infty$，$Y=2^{X/t_*+O(s)}$。最大的实际商数至多 $\rho_* d+O(1)=O(\sqrt{n/\log_2 n})$，普通网的列数为 $O(s)$，其余 $2^{O(s)}$ 因子一致。$\sqrt{12\rho_*}=\sqrt{12\rho}+o(1)$。另一方面域构造的费用只依赖 $n_p=3+\lceil\log_2 p\rceil$ 的指数，$2\sqrt{n_p\log_2 n_p}\le(2/\sqrt m+o(1))X$。若 $\tau=1$，有 $6\varphi(h)/h\ge 6/m$。若 $\tau=1/2$，$D_K\mid h$ 迫使 $h\ge3$，因而 $3\varphi(h)/h\ge6/m$。两种情形都足以吸收前处理。由 (3) 和单链成本式得到 (1)。

## 4. 两类曲线及扭曲

设 $j=1728$ 且普通，曲线是素域中 $y^2=x^3+x$ 的四次扭曲，在代数闭包上同构。把 $q$ 次 Frobenius 经此同构搬回去，就是 $u\pi_p^m$，$u$ 为阶整除四的自同构，$\pi_p$ 为素域模型上的 Frobenius。因 $p\equiv1\bmod4$，这些自同构已在素域定义，与 $\pi_p$ 交换。取 $h$ 为 $m$ 的奇数部分，自同构群上的 $h$ 次幂是双射，所以 $u\pi_p^m$ 有 $K$ 中的 $h$ 次根。同理 $j=0$ 且普通时，取 $h$ 为 $m$ 中与六互素的最大约数即可。此处只需保证根存在，选择程序也会尝试更大的 $h$。

若直接来自素域模型，可取 $h=m$。对 $j=1728$ 且 $4\mid m$ 有 $c\le\sqrt{3\varphi(m)/m}$，尤其 $m=4$ 得 $\sqrt{3/2}$。对 $j=0$ 且 $3\mid m$ 也有同一公式，尤其 $m=3$ 得 $\sqrt2$。这些上界逐条有效。若 $m$ 沿不断包含更多小素数的整段素数乘积增长，即使允许任意扭曲，去掉二和三的素数幂后 $\varphi(h)/h$ 仍可趋于零，于是 $\log_2 T=o(X)$。这条推论不覆盖任意素域上的普通 $j$ 值。

## 5. 二次扭曲与负号

还有一种可直接检测的情形。若 $\nu^h=-\pi$，则 $\pi-1=-(\nu^h+1)$。对迹 $-t$ 用第一节的算法，最后验证负号关系。此时使用
$$
            Z^h+1=\prod_{d\mid 2h,\ d\nmid h}\Phi_d(Z).
$$
将第二节中比较用的上界 $h$ 换成 $2h$。具体地，当 $D_K\mid2h$ 时，集合中每个 $D_K\mid d$ 的项仍一分为二，余下的项有 $2\varphi(d)\le\varphi(2h)$。记 $\tau_-$ 在 $D_K\mid2h$ 时为 $1/2$，否则为 $1$，则有
$$
         c\le\sqrt{6\tau_-\varphi(2h)/h}.
$$
这里根的范数仍是 $p^{m/h}$，因此分母为 $h$。负号并入任一因子，第三节的微分、位长、域构造费用和逐块恢复仍然成立。特别是 $\varphi(2h)\le h$，且 $D_K\mid2h$ 迫使 $h\ge2$ 和 $\varphi(2h)\ge2$。取正负两种检查中最好的结果即可。

例如在 $j=1728$ 的普通素域模型上先扩域到 $m=4$，再作非平凡二次扭曲。此时 $\pi=-\pi_p^4$，虚二次域为 $\mathbb Q(i)$。因为 $-1$ 在该域中没有四次根，正号检查无法取 $h=4$。负号检查可用 $Z^4+1=(Z^2-i)(Z^2+i)$，得到 $c\le\sqrt3$。本节只需直接检验代数等式，不要求输入底域模型及扭曲参数。
