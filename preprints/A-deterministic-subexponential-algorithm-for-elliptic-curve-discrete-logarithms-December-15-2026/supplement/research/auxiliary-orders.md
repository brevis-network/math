# 辅助素数的 Hasse 区间内有多少光滑偶数

本篇的 $P$ 是实数大小参数，$\ell\in[P,2P]$ 才是辅助素数。它可能是输入曲线群阶的因子。目标是在模 $\ell$ 的辅助曲线上得到易消去的点。[群阶分拆](pair-sampling.md)只会用到一小段这样的素数。这里不把原曲线群阶假定为光滑数。全篇 $\log$ 表示自然对数。

## 1. 两种光滑性上限

置 $L=\log P$。对整数 $k\to\infty$ 取
$$
 W=(L-\log 2)/k,\qquad Y=e^W,\qquad
 \mathcal H(\ell)=\{h:\ 2\mid h,\ |h-\ell-1|<\sqrt\ell,\
                  \text{每个素因子均不超过 } eY\}.
$$
下述两个结论的例外素数都至多有 $O(P/L^{10})$ 个。

* **不假定 RH。** 取 $k=\lfloor (L/(10^6\log L))^{1/3}\rfloor$。则
$$
 \log(eY)\le 200 L^{2/3}(\log L)^{1/3},\qquad
 |\mathcal H(\ell)|\ge\sqrt P\,\exp(-O(k(\log L)^3)).            \tag{1}
$$
* **另加固定宽度的无零带。** 取 $k=\lfloor\sqrt{L/\log L}\rfloor$。则
$$
 \log(eY)=(1+o(1))\sqrt{L\log L},\qquad
 |\mathcal H(\ell)|\ge\sqrt P\,
                  \exp(-(1+o(1))\sqrt{L\log L}).                 \tag{2}
$$
这里的附加条件记为 (Z)，指存在固定的 $0<\delta\le 1/2$ 使 Riemann zeta 函数在 $\Re s>1-\delta$ 无零点。普通 RH 足够，不要求其他 Dirichlet $L$ 函数的 GRH。[2026 年 9 月的八分之七无零预印本](https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026)及[十月的十二分之十一版本](https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-October-5-2026)陈述的结论均足以提供 (Z)。本篇不核验这些预印本，明确保留用到的外部条件。

在 (1) 的证明中，约四分之三位置用素数控制重复数，余下的位置用连续整数和取得高频衰减。**只在均方估计以后**删掉素因子特别多的乘积。提前删除会改变后面要估计的指数和。

## 2. 对数尺度上的比较

取 $k$ 个独立的整数变量 $D_i\in[Y/e,eY]$，各自分布下文规定。对
$$
         h=2\prod_{i=1}^k D_i,\qquad
         V=\log(h/P)=\sum_i\log(D_i/Y)
$$
取分布 $\mu$。概率只用于给整数计数。固定一个非负光滑函数 $\psi$，支撑在 $(1,2)$，积分为一。置 $\eta=(64\sqrt P)^{-1}$，记
$$
 F(z)=\int\eta^{-1}\psi((v-z)/\eta)\,d\mu(v).
$$
用另一分布 $\nu$ 同样定义 $G$。若在 $0\le z\le\log 2+\eta$ 上有 $G(z)\gg k^{-1/2}$，并且
$$
              \int_{\mathbb R}|F-G|^2\,dz\ll L^{-30},              \tag{3}
$$
则 $F$ 小于相应下界一半的点集长度为 $O(kL^{-30})$。允许另从 $\mu$ 中去掉总质量 $\ll L^{-30}$ 的乘积，相应非负平滑函数的积分等于去掉的质量，故再去掉 $O(\sqrt k L^{-30})$ 长度即可。

对每个 $\ell$ 考察 $\log(\ell/P)\le z\le\log(\ell/P)+\eta/4$。每一点只在 $O(\sqrt P)$ 个这样的区间内。整段都落在坏集的整数 $\ell$ 因而至多有 $O(PkL^{-30})$ 个。其他 $\ell$ 取任一好点，这时全部贡献的 $h$ 都满足
$$
              \ell e^\eta<h\le\ell e^{9\eta/4},
                 \qquad \ell+1<h<\ell+1+\sqrt\ell .
$$
若每个不同整数 $h$ 的保留质量不超过 $B/P$，则每项对 $F$ 的贡献至多 $64\|\psi\|_\infty B/\sqrt P$，从而
$$
                  |\mathcal H(\ell)|\gg \sqrt P/(B\sqrt k).       \tag{4}
$$

以下 Fourier 变换使用 $e^{-itx}$。由 Plancherel，(3) 左侧是
$$
 \frac1{2\pi}\int_{\mathbb R}|\widehat\psi(-\eta t)|^2
                     |\widehat\mu(t)-\widehat\nu(t)|^2\,dt .      \tag{5}
$$
在 $|t|>P^{7/10}$，只需用两个变换的模不超过一，再对 $\psi$ 分部积分十次。这一尾项是 $O(P^{-3})$。

**连续密度。** 若 $j$ 个独立变量均匀分布在 $[-1,1]$，或各自都取三角密度 $(1-|v|)_+$，则和的密度在 $|v|\le A\sqrt j$ 上为 $\gg_A j^{-1/2}$，其中 $A$ 固定，$j$ 足够大。为核对这一点，单项特征函数分别为 $\sin t/t$ 和 $(\sin(t/2)/(t/2))^2$。令其为 $f$，则 $f(t/\sqrt j)^j$ 在有界段上趋向 $e^{-\sigma^2 t^2/2}$，其中 $\sigma^2$ 是正方差。在 $|t|\le c\sqrt j$ 用 $e^{-c' t^2}$ 控制，在 $c\sqrt j< |t|\le 4\sqrt j$ 用固定小于一的数的 $j$ 次幂，在外侧用 $(2\sqrt j/|t|)^j$。所得 $L^1$ 收敛经 Fourier 反演给出归一化密度的一致收敛，故有上述下界。

## 3. 不用零点假设的高频估计

取 $a=\lceil3k/4\rceil,\ j=k-a$。前 $a$ 个位置只选素数。在对数偏移 $[-1,-1/2]$、$[1/2,1]$ 两段内各自均匀抽取素数，再给这两种分布配权，使 $\log(D_i/Y)$ 的均值为零。由素数定理，各素数的质量至多 $C W/Y$。其单项变换记为 $A(t)$。后 $j$ 个位置在 $[Y/e,eY]$ 的全体整数中按 $1/d$ 成比例取样，单项变换记为 $B(t)$。在 $\nu$ 中只把后 $j$ 个偏移换成 $[-1,1]$ 上的均匀分布，其变换记为 $b(t)$。于是
$$
           \widehat\mu=A^a B^j,\qquad \widehat\nu=A^a b^j .
$$
前 $a$ 个偏移的和以至少 $3/4$ 的概率落在 $[-2\sqrt k,2\sqrt k]$，因为其方差至多 $k$。$j\sim k/4$，故第 2 节的密度下界给出 $G(z)\gg k^{-1/2}$。

在 $|t|\le L^{40}$ 时，按函数 $d^{-1-it}$ 的导数估计和与积分的差，得到 $|B(t)-b(t)|\ll(1+|t|)/Y$。故这一段对 (5) 的贡献至多 $O(k^2 L^{120}/Y^2)$。在
$$
                      L^{40}<|t|\le P^{7/10}
$$
有 $|B(t)|+|b(t)|\ll L^{-30}$。下面核对 $B$。按共轭取 $t>0$，把区间拆为常数个 $(M,R]$，$M\asymp Y$ 为整数且 $R\le2M$。当 $t\le M$ 时，相邻相位差 $t\log(1+1/d)$ 介于 $t/(3M)$ 和一之间且单调，一次分部求和给出未加权前缀界 $O(M/t)$。当 $t\ge M$ 时，使用 [Ford 定理 2](https://arxiv.org/pdf/1910.08209#page=4)，将平移趋于零，得到未加权前缀界
$$
            9.463 M \exp(-(\log M)^3/(133.66(\log t)^2)).
$$
这里 $W^3/L^2\ge (1-o(1))10^6\log L$。两种情形再分部求和加上 $1/d$ 的权并归一化，均得到所需估计。

**素数部分的均方。** 写 $A(t)^a=\sum_m c_m (m/Y^a)^{-it}$。由唯一分解，$c_m\le a!(C W/Y)^a$，且 $\sum_m c_m=1$。设 $U=(eY)^a$。对 $m\ne m'$ 有 $|\log(m/m')|\ge |m-m'|/U$。直接积分展开的平方得
$$
 \int_{-P^{7/10}}^{P^{7/10}}|A(t)|^{2a}dt
 \ll (P^{7/10}+U\log(2U))\max_m c_m
 \le L^{3k}.                                                       \tag{6}
$$
最后一步用 $Y^a\ge(P/2)^{3/4}$ 和 $a,W\le L$。高频部分对 (5) 的贡献至多 $L^{3k} (C' L^{-30})^{2j}=o(L^{-30})$，这就证明了 (3)。

## 4. 从有序乘积到不同偶数

写 $\Omega(d)$ 为按重数计的素因子个数。对后 $j$ 个位置，
$$
 \mathbb E( (3/2)^{\Omega(D_i)})\ll
  \sum_{d\le eY}\frac{(3/2)^{\Omega(d)}}d
 \le \prod_{r\le eY,\ r\ {\rm prime}}(1-3/(2r))^{-1}
 \le L^{O(1)} .
$$
最后一步只需 $\sum_{r\le eY}1/r=O(\log\log(eY))$。由独立性和 Markov 不等式，$\Omega(h/2)>k(\log L)^2$ 的总质量小于 $L^{-30}$。去掉这些乘积。保留的每个 $h/2$ 最多有 $k^{\Omega(h/2)}$ 个有序分配，逐个把带编号的素因子放入各个位置即可得到上界。每一有序组的概率至多 $(C W/Y)^k$。因 $Y^k=P/2$，可在 (4) 取
$$
                     B=\exp(O(k(\log L)^3)).
$$
与 (3) 合并即为 (1)。即使有些整数位很不光滑，它们本身也不超过 $eY$，所以不需要再筛它们的素因子。

## 5. 只加固定宽度的无零带时

改为每个位置都取素数 $r$，权与
$$
                \frac{\log r}{r}(1-|\log(r/Y)|)_+
$$
成比例。用 $b_1(t)=(\sin(t/2)/(t/2))^2$。在条件 (Z) 下，未归一化的单项变换满足
$$
 \sum_r\frac{\log r}{r}(1-|\log(r/Y)|)_+(r/Y)^{-it}
   =b_1(t)+O(W^2 Y^{-\delta}\log(3+|t|)).                              \tag{7}
$$
这里沿用 [Hermes Agent 的素数三角权估计，定理 3.2](https://hexagonmath.org/pdf/2612.00954v1#page=9)中模数一的思路，把移动后的直线改到 (Z) 的范围内。用 $\Lambda$ 加权并含素数幂后，在 $\Re s=1+1/W$ 上积分
$$
 \frac1{2\pi i}\int -\frac{\zeta'}{\zeta}(s)
       Y^{s-1}\,\frac{e^z+e^{-z}-2}{z^2}\,ds,\qquad z=s-1-it .
$$
Mellin 反演给出所需的和，$z=0$ 可去。移到 $\Re s=1-\delta+1/W$，只经过 $s=1$ 的极点，其留数为 $b_1(t)$。用 $(s-1)\zeta(s)/(s+1)$ 的解析对数，在圆心 $2+iv$、半径 $1+\delta-1/(4W)$ 的圆盘内作 Borel–Carathéodory 估计。(Z) 保证圆盘内无零，实部上界为 $O(\log(3+|v|))$，由 $\zeta$ 的多项式增长即得，圆心的对数可按 Euler 乘积固定。半径缩到 $1+\delta-1/(2W)$ 后模长上界多一个 $O(W)$。再用半径 $1/(2W)$ 的 Cauchy 估计，导数为 $O(W^2\log(3+|v|))$。在新直线上恢复极点因子的对数导数只多 $O(1)$。核为 $O((1+|v-t|)^{-2})$，水平边的积分趋于零，余下直线给出 (7) 的误差。删掉高次幂至多损失 $O(W^2/\sqrt Y)$，由按次数直接计数可得。

由 $t=0$ 归一化，单项变换 $A_1$ 与 $b_1$ 在 $|t|\le P^{7/10}$ 相差至多 $\epsilon=L^4Y^{-\delta}$。取 $\widehat\nu=b_1^k$，第 2 节给出 $G(z)\gg k^{-1/2}$。在 $|t|\le L^{40}$ 用 $k\epsilon$ 估计两种 $k$ 次幂的差。在 $L^{40}<|t|\le P^{7/10}$ 上，二者的模都至多 $4/t^2+\epsilon\ll L^{-30}$。对 $b_1^k$ 可直接平方积分。对 $A_1^k$ 仍令 $a=\lceil3k/4\rceil$，素数位置的最大质量至多 $CW/Y$，所以 (6) 给出
$$
  \int_{L^{40}<|t|\le P^{7/10}} |A_1(t)|^{2k}\,dt
      \le L^{3k}(C' L^{-30})^{2(k-a)}=o(L^{-30}).
$$
这一步是只需固定宽度的原因。若对全部高频只用上确界乘区间长度，就会额外要求 $\delta$ 有明确的下界。于是 (3) 成立。最后一份 $h$ 至多有 $k!$ 次排序，每个位置质量至多 $C W/Y$。所以
$$
  \log(2k!(C W)^k)\le k(\log L+O(1))
                 =(1+o(1))\sqrt{L\log L}.
$$
代入 (4) 即为 (2)。这里并没有对每个辅助素数的 Hasse 区间作保证。

## 6. 在主问题中的两种取法

设 $q$ 为原输入域大小，$n=3+\lceil\log_2 q\rceil$、$X=\sqrt{n\log_2 n}$、$u=\lceil\log_2 n\rceil$，取 $U_0=2^{\lfloor\sqrt{nu}/4\rfloor}$。记 $L_q^*=\log q$、$V=\sqrt{L_q^*\log L_q^*}=(\log 2+o(1))X$。以下总令 $P\to\infty$。

* 令 $\log(2P)\le 10^{-6}(L_q^*)^{3/4}(\log L_q^*)^{1/4}$。按 (1)，$\log(eY)\le(0.02+o(1))V$，且 $k(\log L)^3=o(V)$。
* 加 (Z) 时允许 $2P\le q^{1/1000}$。按 (2)，$\log(eY)$ 及不同整数计数的对数损失都至多 $(1/\sqrt{1000}+o(1))V$。

因此两种范围中除已述例外外，均有至少 $\sqrt\ell\,2^{-X/16}$ 个可用的偶数，且其素因子都不超过 $U_0$。这两个余量是为了使[群阶上的确定性试验](pair-sampling.md)有同一套参数。两种取法都只在证明里指定 $P$，算法看不到未知素因子的大小。
