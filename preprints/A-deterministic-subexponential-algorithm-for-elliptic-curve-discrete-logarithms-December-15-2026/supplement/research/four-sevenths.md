# 用大值集合缩小辅助偶数的光滑性上限

本篇给出[辅助素数上的光滑偶数](auxiliary-orders.md)的另一种无条件估计。用自然对数，令
$$
 \begin{gathered}
 L=\log P,\quad l=\log L,\quad 4/7\le\omega\le7/8,\quad
 W_0=C L^\omega l^{1-\omega},\\
 k=\lfloor (L-\log 2)/W_0\rfloor,\quad W=(L-\log 2)/k,\quad Y=e^W .
 \end{gathered}
$$
这里 $\omega,C>0$ 固定，在 $\omega=4/7$ 时取 $C\ge10^8$。下面的估计只要求 $P$ 充分大。常数没有按实际输入大小优化。

**候选定理。** 除去 $O(P/L^{40})$ 个整数外，每个 $P\le x\le 2P$ 的区间
$$
             x+1<h<x+1+\tfrac12\sqrt x
$$
中，至少有
$$
 \sqrt P\exp(-R),\qquad R=
 \begin{cases}
    O(k l^2), &\omega=4/7,\\
    (1+o(1))k l, &\omega>4/7
 \end{cases}                                                       \tag{1}
$$
个不同的偶数 $h$，全部素因子均不超过 $eY$。还可要求 $h$ 是第 1 节所选的乘积，剔除任意总概率不超过 $L^{-60}$ 的有序组。该剔除条件可随 $P$ 变化，例外整数集合也可随之变化。稍后对中心是素数或素数平方的情形分别按区间覆盖计数。没有用到 RH、GRH 或固定宽度无零带。

证明用到 [Ford 定理 3](https://arxiv.org/pdf/1910.08209#page=6)的显式均值界和[引理 5.1](https://arxiv.org/pdf/1910.08209#page=42)中的指数和估计。需要把归一化后的界压到严格小于一。若直接引用其定理 2，常数 $9.463$ 会在这里造成问题。另一个关键是只在素数和很大的一小部分频率上使用这个较弱的衰减。

## 1. 两种因子和比较分布

取
$$
 j=\begin{cases}\lfloor k/4\rfloor,&\omega=4/7,\\
                  \lfloor k/l^3\rfloor,&\omega>4/7,\end{cases}
 \qquad a=k-j.
$$
两种取法都有 $j/\sqrt k\to\infty$。取 $k$ 个独立因子 $D_i$，考察 $h=2\prod_iD_i$，故 $\log(h/P)=\sum_i\log(D_i/Y)$。

前 $a$ 个因子独立同分布，按[辅助偶数第 3 节](auxiliary-orders.md#3-不用零点假设的高频估计)在 $\log(D_i/Y)\in[-1,-1/2]$ 和 $[1/2,1]$ 中分别均匀抽取素数，两个区间配权使均值为零。由素数定理，每个素数的概率至多 $C_1 W/Y$。前 $a$ 个偏移量的和 $S$ 满足 $\Pr\{|S|\le2\sqrt k\}\ge3/4$。分成长度不超过 $2\sqrt j$ 的小区间，至少有一个中心 $z_0$ 满足
$$
 |z_0|\le 2\sqrt k,\qquad
                  \Pr\{|S-z_0|\le\sqrt j\}\gg\sqrt{j/k}.          \tag{2}
$$
这里的选择只用于证明。

取 $\mu=\int_1^2\log u\,du=2\log2-1$，
$$
       N=\lfloor Y\exp(-\mu-z_0/j)\rfloor .
$$
后 $j$ 个因子取 $(N,2N]$ 上均匀整数。由于 $z_0/j=o(1)$，全部因子仍在 $[Y/e,eY]$ 中。比较分布把后 $j$ 个因子换成 $NU$，其中 $U$ 在 $[1,2]$ 上连续均匀。令 $A(t),B(t),b(t)$ 分别为单个素数、均匀整数及连续因子的对数偏移量的特征函数，约定用 $\exp(-itx)$。两种总分布的变换是 $A^a B^j$ 与 $A^a b^j$。

比较分布在 $[-1,2]$ 上的密度为 $\gg k^{-1/2}$。确实，$\log U-\mu$ 有正方差 $\nu$，其特征函数 $f$ 满足 $|f(t)|\ll(1+|t|)^{-1}$，在 $t\ne0$ 时模严格小于一，在零点附近 $f(t)=1-\nu t^2/2+O(|t|^3)$。故 $f(t/\sqrt j)^j$ 在 $L^1$ 中趋于 $\exp(-\nu t^2/2)$。把 $|t|$ 依次限在 $[0,c\sqrt j]$、$[c\sqrt j,C_2\sqrt j]$ 及余段，分别使用高斯控制、紧区间内的严格上界及最后的幂次衰减即可。反演后这 $j$ 项和的密度在 $[-3\sqrt j,3\sqrt j]$ 上为 $\gg1/\sqrt j$。连续项均值之和为 $-z_0+O(j/Y)$，用 (2) 即得断言。此处把连续比较量的中心对准一个实际有质量的区间，不要求素数的分布随 $k$ 一致满足局部极限定理。

## 2. 保留接近一的指数和上界

记 $T=P^{7/10}$。对 $L^{100}\le |t|\le T$ 有
$$
                    |B(t)|\le \exp(-10^{-8} W^3/L^2)
                   \qquad (N\le |t|\le T).                    \tag{3}
$$
在 $L^{100}\le|t|<N$ 另用 $|B(t)|\ll |t|^{-1}$。后式来自相邻相位差 $|t|\log(1+1/m)$ 单调、介于 $|t|/(3N)$ 和一之间。将相邻项之差除以相位乘子的差后分部求和即可。两种界分开，是因为当 $W^3/L^2$ 很大时，不能把低频的幂次界也写成 (3)。

为证明 (3)，设 $t>0$，$\lambda=\log t/\log N$。当 $1\le\lambda\le1000$ 时，[Ford 定理 2](https://arxiv.org/pdf/1910.08209#page=4)立即给出所需结果。该文的平移可趋于零，因和为有限和。其余情形取
$$
        d=\lceil2\lambda\rceil,\quad M=\lfloor N^{1/4}\rfloor,\quad
        b_*=4d^2,\quad D=d(d+1)/2.
$$
用 [Ford 引理 5.1](https://arxiv.org/pdf/1910.08209#page=42)，两个平移长度都取 $M$，第二组取全体 $1,\ldots,M$，两个矩阶均取 $b_*$，保留从一到 $d$ 的全部方程。其上界除以 $N$ 得
$$
 |B(t)|\le \frac{2M^2}N+\frac{t(M^2)^{d+1}}{dN^{d+1}}
    +\left((5b_*)^d M^{-4b_*+D} J_{b_*,d}(M)^2
                \prod_{i=1}^d U_i\right)^{1/(2b_*^2)},             \tag{4}
$$
其中 $J_{b_*,d}$ 是 Vinogradov 积分，且
$$
 U_i=\min\left(2b_*M^i,\ 4+\frac{b_* t M^i}{\pi i N^i}
                              +\frac{4\pi i(2N)^i}{b_*t M^i}\right).
$$
这里 $i$ 是正整数下标。前两项相加至多 $3N^{-1/2}$。第二个分式中的 $t$ 在分母，估计 $U_i/M^i$ 时要再除以 $M^i$。

据 [Ford 定理 3 的第二个断言](https://arxiv.org/pdf/1910.08209#page=6)，
$$
           J_{b_*,d}(M)\le d^{3d^3}M^{2b_*-D+0.001d^2}.
$$
该断言给出某个 $u\le 3.21432d^2$，将积分中多出的 $2(b_*-u)$ 次幂用 $M^{2(b_*-u)}$ 控制就给出本式。

对 $5\lambda/4\le i\le3\lambda/2$，有
$$
        i/4\ge\lambda/4,\qquad i-\lambda\ge\lambda/4,\qquad
                          \lambda-i/2\ge\lambda/4 .
$$
将 $U_i$ 第二项选择中的三项分别除以 $M^i$，以上三个量就是可取的 $N$ 幂次节省。用 $M\ge N^{1/4}/2$ 后，损失至多 $\exp(O(d+\log d))$，故一致地 $U_i/M^i\le N^{-\lambda/5}$。这样的 $i$ 至少有 $\lambda/5$ 个。其余位置用 $2b_*$。于是 (4) 根号内量的对数至多
$$
 \left(-\lambda^2/25+0.002d^2/4\right)\log N+O(d^3\log d)
                    \le -0.03\lambda^2\log N .                    \tag{5}
$$
最后一步用 $d\le3\lambda$ 以及
$$
 \frac{d\log d}{\log N}\ll \frac{L l}{W^2}=o(1).
$$
这正是保留矩估计中常数的用途。因为 $2b_*^2\le2592\lambda^4$，第三项至多 $\exp(-10^{-5}\log N/\lambda^2)$。又 $\log N=W+O(1)$、$\log t\le 0.7L$。当 $W^3/L^2\le1$ 时，两种衰减常数间的差给出至少常数倍 $W^3/L^2$ 的余量，大于 $3N^{-1/2}$。当 $W^3/L^2>1$ 时用 $W^3/L^2=o(W)$ 吸收该余项。由此得到 (3)，包括右端趋于一的情形。

## 3. 素数和很大的频率

令
$$
           r=\left\lceil10^5 L\sqrt l/W^{3/2}\right\rceil,\quad
           H=\left\lfloor \exp(r(W+1))\right\rfloor,\quad
           D_0=\exp(1000r l).
$$
有 $rW=o(L)$，$r l=o(rW)$。下述大值集合的长度满足
$$
      \operatorname{meas}\{t\in[-T,T]: |A(t)|> L^{-200}\}
                                      \le \exp(1500r l).          \tag{6}
$$
这里只对短得多的 $r$ 重乘积作均方估计。

设 $\nu_m$ 为 $r$ 个独立素数因子乘积恰为 $m$ 的概率。它支撑在 $1\le m\le H$，由唯一分解有
$$
           H\sum_m\nu_m^2\le H\max_m\nu_m
                 \le H r!(C_1W/Y)^r\le\exp(4r l).
$$
对 $D_0\le |v|\le 2T$，有
$$
                      \frac1H\left|\sum_{m\le H}m^{-iv}\right|
                             \le \exp(-800r l).                   \tag{7}
$$
先设 $D_0\le |v|\le\sqrt H$，直接与积分比较得上界 $O(|v|^{-1}+(1+|v|)\log H/H)$。余下时略去至多 $O(H^{1/4})$ 个小整数，其余分为二进段，基长 $M'\ge H^{1/4}/2$。可用固定二次幂作为起点，最后一段允许不完整。若 $|v|<M'$，则用相邻相位差得到 $O(M'/|v|)$。若 $|v|\ge M'$，用 Ford 定理 2，指数中的节省至少为
$$
       \frac{(\log M')^3}{133.66(\log |v|)^2}
            \ge \frac{(rW)^3}{10^5 L^2}\ge10^5 r l .
$$
各段基长之和为 $O(H)$，因此 (7) 成立。这里使用定理 2 的固定常数是安全的。

在 (6) 的集合中取极大的 $D_0$ 分离点集 $t_1,\ldots,t_R$。向量 $u_i=(m^{it_i}/\sqrt H)_{1\le m\le H}$ 的 Gram 矩阵对角为一，非对角项由 (7) 控制，故算子范数至多 $1+R\exp(-800r l)$。令 $v=(\sqrt H\,\nu_m)_m$，有 $|\langle v,u_i\rangle|=|A(t_i)|^r$。于是
$$
          R\exp(-400r l)\le \sum_i|\langle v,u_i\rangle|^2
                      \le \exp(4r l)\big(1+R\exp(-800r l)\big).
$$
吸收右端第二项，得 $R\le2\exp(404r l)$。每点覆盖长度至多 $2D_0$，得到 (6)。本步对同一批频率使用一张 Gram 矩阵，未要求各素数和的值相互独立。

## 4. 均方积分中分开两套界

按[辅助偶数第 2 节](auxiliary-orders.md#2-对数尺度上的比较)取 $\eta=(64\sqrt P)^{-1}$，取支撑于 $(1,2)$、积分一的非负光滑函数 $\psi$。令 $F(z)$ 是 $\eta^{-1}\psi((\log(h/P)-z)/\eta)$ 在整数分布上的期望，$G(z)$ 用连续比较分布。由第 1 节，在 $[0,\log2+\eta]$ 上有 $G(z)\gg k^{-1/2}$。由 Plancherel，
$$
       \int_{\mathbb R}|F-G|^2\,dz =
       \frac1{2\pi}\int_{\mathbb R}
          |\widehat\psi(-\eta t)|^2|A(t)|^{2a}|B(t)^j-b(t)^j|^2\,dt .
                                                                    \tag{8}
$$
在 $|t|>T$ 对 $\psi$ 分部积分十次，贡献为 $O(P^{-3})$。在 $|t|\le L^{100}$，直接比较整数和与积分得 $|B-b|\ll(1+|t|)/N$，故该段贡献为 $O(j^2 L^{300}/N^2)$。

对中间段 $L^{100}<|t|\le T$，先处理 $|A|\le L^{-200}$。取 $a_0=\lceil 0.71 k\rceil$，则 $a-a_0\ge0.03k$ 且 $Y^{a_0}>T$。展开 $A^{a_0}$，乘积的最大概率为 $a_0!(C_1 W/Y)^{a_0}$。按[辅助偶数式 (6)](auxiliary-orders.md#3-不用零点假设的高频估计)，有
$$
              \int_{-T}^T|A(t)|^{2a_0}\,dt\le L^{3k}.
$$
事实上各乘积 $m$ 不超过 $U=(eY)^{a_0}$，对不同 $m,n$ 的相位差积分后取模，使用 $2U/|m-n|$ 即得 $O((T+U\log(2U))\max_m\Pr\{m\})$。故这部分对 (8) 的贡献至多 $O(L^{3k-400(0.03k)})$。

再处理 $|A|>L^{-200}$。由 (3)、(6)、(3) 前后的低频说明及 $|b(t)|\ll1/|t|$，这部分贡献至多
$$
       O\left(\exp(1500r l)
            \left[\exp(-10^{-8}jW^3/L^2)+L^{-100j}\right]\right).
                                                                    \tag{9}
$$
两项均比 $L^{-100}$ 小。为说明第一项的余量，$r l=O(l+L l^{3/2}/W^{3/2})$，而 $jW^3/L^2$ 与 $W^2/L$ 或 $W^2/(L l^3)$ 同阶。当 $\omega>4/7$ 时，$2\omega-1>1-3\omega/2$，且 $2\omega-1>0$。在 $\omega=4/7$ 处，两项幂次相同，这时
$$
 \begin{aligned}
 1500r l &\sim 1.5\cdot10^8 C^{-3/2} L^{1/7}l^{6/7},\\
 10^{-8} jW^3/L^2 &\sim (10^{-8}/4)C^2 L^{1/7}l^{6/7}.
 \end{aligned}
$$
选择 $C\ge10^8$ 保证第二行远大于第一行。两种取法均有 $j/r\to\infty$，所以 (9) 第二项也足够小。由此证明
$$
                    \int_{\mathbb R}|F-G|^2\,dz\ll L^{-100}.       \tag{10}
$$
在临界情形，单个整数和只能提供接近一的上界。若先用整个素数部分的 $L^{3k}$ 界，再逐点乘上整数和的衰减，就无法得到 (10)。

## 5. 去重、删点和中心数

写 $\Omega$ 表示计重数的素因子个数。对任一整数位置有
$$
        \mathbb E(3/2)^{\Omega(D_i)}
          \ll\prod_{p'\le eY,\ p'\ {\rm prime}}
                          (1-3/(2p'))^{-1}\le L^{O(1)}.
$$
这是把均匀权放宽为 $2/D_i$，再用 Euler 乘积和素数倒数和。由 Markov 不等式，取绝对常数 $C_3$ 充分大，删去 $\sum_{i>a}\Omega(D_i)> C_3 j l$ 的组只损失 $O(L^{-100})$ 的概率。还可再删去题设的 $L^{-60}$ 总概率。删点在 (10) 后进行，不对删点后的单项和使用 (3)。

剩下每个 $h/2$ 的有序分配数至多 $k^{a+C_3j l}$，因为其每一个带编号的素因子都可指定所属的位置。每一组的概率至多 $(C_4 W)^k e^{-kW}$。因此每个 $h$ 的剩余质量至多
$$
         P^{-1}\exp\{k\log W+(a+C_3 j l)\log k+O(k)\}
                      \le P^{-1}\exp(R)
$$
且可取 (1) 的 $R$。第二种取法用到 $j l\log k=o(k l)$ 和 $\log(W k)=l+o(1)$。

令 $F_1$ 为删点后未另作归一化的平滑函数。有 $\int(F-F_1)\ll L^{-60}$，且处处 $F_1\le F$。由 (10)、Chebyshev 不等式与第 1 节的密度下界，存在常数 $c_0>0$ 使
$$
       \operatorname{meas}\{z\in[0,\log2+\eta]:
                      F_1(z)< c_0/\sqrt k\}
          \ll kL^{-100}+\sqrt k L^{-60}\ll L^{-58}.                \tag{11}
$$
对中心 $x\in[P,2P]$ 取 $[\log(x/P),\log(x/P)+\eta/4]$。只要这一小段内有一个好点，所有参加的 $h$ 都满足
$$
          xe^\eta<h\le xe^{9\eta/4}<x+1+\tfrac12\sqrt x
$$
且 $h>x+1$。每个不同整数贡献至多 $64\|\psi\|_\infty e^R/\sqrt P$。将 $O(\log k+1)$ 吸收进 $R$ 即得 (1)。同一点被整数中心小段覆盖至多 $O(\sqrt P)$ 次，被素数平方中心小段覆盖至多一次。因此对 $a'=1,2$，在 $x=p^{a'}$ 中至多排除 $O(P^{1/a'}L^{-50})$ 个中心。对全体整数则至多排除 $O(P L^{-50})$ 个。证毕。

**用途与限制。** (11) 只用于宽度为常数乘 $\sqrt P$ 的短区间。本文没有证明每个中心都有 (1) 中的光滑偶数，也没有假设每个中心的光滑数数量与平均密度相同。[两次应用](nested-blocks.md)给出对每个域的计数改进，以及允许少量例外域时的时间改进。

## 6. 有限核对

[计算程序](../../../../experiments/ec-dlog/research/test_four_sevenths.py)核对矩积分的有限计数、两次 Hölder 后的整数约束、对数幂次、不同乘积的权、Gram 矩阵和大值集合覆盖。其[记录](../../../../experiments/ec-dlog/research/test_four_sevenths.log)不涉及实际规模的因子搜索。[Lean 局部证明](../../../../lean/ec-dlog/research/FourSevenths.lean)核对 (5)、(7)、(9) 所需的代数量及两层参数换算。未把 Ford 定理、均值估计或渐近上界作为已形式化结果。
