# 在每个 Hasse 区间中取到接近八分之五次幂的约数

设 $q=p^f$，$L=\log q$，$n=3+\lceil\log_2 q\rceil$，$X=\sqrt{n\log_2 n}$，自然对数只写 $\log$。本篇结合[辅助偶数计数](auxiliary-orders.md)和[群阶分拆](pair-sampling.md)，给出新的候选上界。曲线可在任意大素域上。检查本身与通过后的确定性时间都不使用 RH。另列的正比例结论只需 zeta 函数有固定宽度的无零带。

## 1. 两种计数与可检查的位长

对每条曲线自行计算群阶 $N$，按群阶分拆第 2 至 3 节得到乘积仍为 $N$ 的若干块，记
$$
           \tau_0=\frac1{\lceil\log_2 n\rceil},\qquad
           b_\tau=\lceil (3/8+4\tau)n\rceil+2 .
$$
检查每块的二进制位长是否均不超过 $b_\tau$。$\tau$ 取 $\tau_0$ 或一个固定的正有理数 $\tau\le1/1000$。对通过的全部曲线，任给两点求最小非负标量或判无解。确定性最坏位时间及工作位满足
$$
 \log_2 T\le\left(\sqrt{12(3/8+4\tau)}+o(1)\right)X,\qquad
                      S_{\rm work}\le2^{O(\sqrt n)}.               \tag{1}
$$

**在每个充分大的有限域内**，有如下下界。

* 取 $\tau=\tau_0$，至少有
$$
              q\exp\!\big(-O(L^{1/4}(\log L)^{3/4})\big)            \tag{2}
$$
个普通曲线同构类通过。此时 (1) 的时间主常数为 $3/\sqrt2=2.12132\ldots$。计数不使用 RH 或 GRH。
* 若另加[无零带条件 (Z)](auxiliary-orders.md#1-两种光滑性上限)，对每个上述固定 $\tau$，至少有 $c_\tau q$ 个普通曲线同构类通过，其中 $c_\tau>0$ 与域无关。例如 $\tau=1/1000$ 给出时间主常数 $\sqrt{4.548}<2.14$。也可以用任意固定的 $c>3/\sqrt2$，把 $\tau$ 取得足够小。这里的比例下界随参数变化。普通 RH 足以推出 (Z)，不需要 Dirichlet $L$ 函数的 GRH。

与[旧光滑部分检查](smooth-part.md)相比，现在允许拿来分拆的素因子远大于直接试除的上限。两项都只对检查通过的同构类给出较小常数。若群阶本身是接近 $q$ 的素数，将只有一块，仍需一般方法。

## 2. 两个不等长的整数集合

取
$$
 \begin{aligned}
      w&=10^{-7} L^{3/4}(\log L)^{1/4} &&(\tau=\tau_0),\\
      w&=\tau L/100 &&(\tau\text{ 固定，正比例计数}).
 \end{aligned}
$$
在 $\log\ell\in[(1-\tau/16)w,w]$ 内取[满足辅助偶数条件](pair-sampling.md#1-两个辅助域上的分离事件)的素数 $\ell$，排除 $p$。从对数区间的左半和右半分别取两组，不共用端点。每组素数的倒数和 $\gg\tau$。事实上每半段有 $\gg\tau w$ 个完整二进段 $(P,2P]$，素数定理给出每段倒数和 $\gg1/w$。[辅助计数第 6 节](auxiliary-orders.md#6-在主问题中的两种取法)排除的倒数和为 $O(w^{-10})$ 每段，删掉 $p$ 也无碍。各素数均在群阶分拆给定的上下限之内，每个都小于 $q^{\tau}$。

对左、右两组分别取最接近
$$
          (1/2-3\tau/2)L/w,\qquad (1/8-\tau/2)L/w
$$
的整数 $k_1,k_2$。左组中的 $k_1$ 个不同素数相乘，所得集合记为 $\mathcal A$，右组相应得到 $\mathcal B$。由 $w/L\le\tau/100$ 和单个素数的范围，
$$
 \begin{aligned}
           q^{1/2-2\tau}\le a&\le q^{1/2-\tau} &&(a\in\mathcal A),\\
           q^{1/8-\tau}\le b&\le q^{1/8}       &&(b\in\mathcal B).
 \end{aligned}                                                       \tag{3}
$$
因而 $M=ab$ 平方自由，且 $q^{5/8-3\tau}\le M\le q^{5/8-\tau}$。每个 $M$ 唯一确定这两个因子。

置 $k=k_1+k_2$，$H_A=\sum_{a\in\mathcal A}1/a$，对 $H_B$ 作相同定义。按素数倒数归一化独立取样，因为最大单项概率 $\ll e^{-w/2}/\tau$，有重复的概率至多 $O(k^2 e^{-w/2}/\tau)=o(1)$。除以各自的排序数，
$$
            H_AH_B\ \ge\ (1-o(1))\frac{(c_1\tau)^k}{k_1!k_2!}.
                                                                       \tag{4}
$$
这里 $c_1>0$ 为常数。第一种取法下 $k=O((L/\log L)^{1/4})$，故右端至少为 $\exp(-O(L^{1/4}(\log L)^{3/4}))$。第二种取法下整个右端有只依赖 $\tau$ 的正下界。

以下先证明，从 $a,b$ 所在的大区间向内取**任意两个子集**，对 (3) 都有
$$
 \sum_{a,b}\sum_{r\in\mathbb Z}
    \psi\!\left(\frac{abr-q-1}{\sqrt q}\right)
       =\sqrt q H_AH_B+O(\sqrt q\,q^{-\tau/4}).                    \tag{5}
$$
$\psi$ 是一个固定的非负光滑函数，积分为一，支撑在 $[1/4,1/2]$。还会证明 $p\le q^{\tau/100}$ 时，只取 $abr\equiv1\bmod p$ 的和，主项乘 $1/p$，误差阶不变。要求这两组整数都与 $p$ 互素时才使用该附加结论。这个估计把原来的逐域倍数计数推进到超过 $\sqrt q$，无需改变 Hasse 区间的长度。

## 3. 把频率与较短的一组整数一起求和

写 $\mathrm e(t)=\exp(2\pi i t)$。设 $A\le a<2A,\ B\le b<2B,\ H\le h<2H$，三个集合均可不完整，$A,B,H\ge1$。取任意模长不超过一的 $u_a,v_{bh}$，及非零实数 $Z$。令 $F=|Z|H/(AB)$。有
$$
 \frac1{ABH}\left|\sum_{a,b,h}u_a v_{bh}\,
                          \mathrm e\left(\frac{Z h}{a b}\right)\right|
 \ll
       \sqrt{\frac{\log(2BH)}{BH}}
          +\frac{F^{1/4}}{\sqrt A}+F^{-1/4}.                     \tag{6}
$$
这里零权可以编码任意删项。关键是先把 $h,b$ 一起放进 Cauchy 不等式的内和。

**相同比值。** 展开平方后，对每对 $(b,h),(b',h')$ 置
$$
              d=|hb'-h'b|,\qquad \Delta=d/(BH).
$$
相同比值对数至多为 $O(BH\log(2BH))$。以最简分数 $v/u$ 表示比值，每个代表是 $(gu,gv)$。若 $g\in[2^j,2^{j+1})$，允许的 $u,v$ 至多有 $O(BH/2^{2j})$ 组，每组的全部比例数至多 $O(2^j)$，平方再求和即可。对不同的比值还有
$$
        \sum_{d>0} \Delta^{-1/2}\ll (BH)^2,                       \tag{7}
$$
左边按有序对求和。固定 $b,h$，写 $g=\gcd(b,h)$。给定 $d>0$ 必须有 $g\mid d$，且两种符号各自的整数解沿步长 $(b/g,h/g)$ 排列，在盒内至多 $O(g)$ 个。故 $0<d\le D$ 的解数为 $O(D)$，对 $D$ 作二进求和即得 (7)。以上不要求 $H$ 大于 $B$。

**不同的比值。** 对 $a$ 作 Cauchy 后丢掉外权，对完整 $a$ 段上的相位 $Z(h/b-h'/b')/a$ 使用 [van der Corput 二阶导数估计，定理 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8)。二阶导数的绝对值与 $F\Delta/A^2$ 同阶。故除以 $A$ 后，内和至多为
$$
                       O\left(\frac{\sqrt{F\Delta}}A+
                                          \frac1{\sqrt{F\Delta}}\right).
$$
对相同比值用常数界，其余按 $\Delta\le4$ 和 (7) 求和。所得归一化平方上界为 $O(\log(2BH)/(BH)+\sqrt F/A+1/\sqrt F)$。开方得 (6)。

## 4. 逐域的短区间估计

取 $\psi$ 还满足 $|\widehat\psi(\xi)|\le C\exp(-c\sqrt{|\xi|})$，使用 $\mathrm e(-\xi x)$ 的变换约定。为得到这样一个函数，将长为 $1/(16j^2)$、中心为零的均匀概率分布对 $j\ge1$ 卷积，再平移到 $3/8$。总长度小于 $1/4$，绝对收敛的随机级数给出极限概率测度。其 Fourier 变换是各个 sinc 的乘积，前 $\lfloor\sqrt{|\xi|}/8\rfloor$ 个因子各自的模至多 $1/2$。此衰减保证反演给出光滑密度。选择这个衰减率可让 $\tau_0$ 随 $q$ 减小。

设 $v=1$ 或 $p\le q^{\tau/100}$。第二种情况按 $a,b$ 各自的模 $v$ 剩余类分组，这样 $r\equiv r_0=(ab)^{-1}\bmod v$ 固定。第一种取 $r_0=0$。对 $r$ 作 Poisson 求和得
$$
   \frac{\sqrt q}{vab}\sum_{h\in\mathbb Z}
          \widehat\psi\left(\frac{h\sqrt q}{vab}\right)
          \mathrm e\left(\frac{h r_0}v-\frac{h(q+1)}{vab}\right).
                                                                       \tag{8}
$$
零频率正好给出主项。把 $a,b$ 取为二进段 $[A,2A),[B,2B)$ 与 (3) 的交。置
$$
                H_*=\frac{vAB}{\sqrt q}\,q^{\tau/100}.
$$
对 $|h| >H_*$，上述变换衰减保证即使求遍所有段和所有 $a,b$，尾项也是 $O(q^{-2})$。因为 $q^{\tau/200}$ 比 $L$ 的任何固定幂都大。

剩余正负频率分开，按 $H\le|h|<2H$ 分段，$H\le H_*$。将 $\widehat\psi$ 写回积分后，相位正是 (6) 中的
$$
       Z=\pm(q+1+x\sqrt q)/v,\qquad x\in[1/4,1/2].
$$
把 $A/a,B/b$ 和 $\mathrm e(h r_0/v)$ 放进有界权，故每段除去 $\sqrt q/v$ 后的误差至多为 (6) 右侧乘 $O(H)$。三项分别随 $H$ 按 $H^{1/2}\sqrt{\log(2BH)},H^{5/4},H^{3/4}$ 增长，均可在 $H=H_*$ 估计。此时 $F\asymp q^{1/2+\tau/100}$。用 $A\le q^{1/2-\tau}$、$B\le q^{1/8}$ 得
$$
 \begin{aligned}
 \sqrt{H_*/B}&\le q^{-0.49\tau},\\
 H_* F^{1/4}/\sqrt A&\ll q^{-0.4775\tau},\\
 H_* F^{-1/4}&\ll q^{-0.9825\tau}.
 \end{aligned}                                                       \tag{9}
$$
例如第二行先约掉 $\sqrt A$，余下是 $v\sqrt A B q^{-1/2+\tau/100}F^{1/4}$。至多 $v^2$ 个剩余类对，加回 $1/v$ 后最多损失 $q^{\tau/100}$。二进段数和其他对数因子共 $L^{O(1)}$。故全部误差足以给出 (5) 和同余版本。若先对每个 $h$ 各自使用 Cauchy，就会失去第一行中的一个 $H_*^{1/2}$ 因子，无法按当前宽度推出所需误差。

## 5. 不同整数和实际分拆

用第 2 节的 $\mathcal A,\mathcal B$。若 $p\le q^{\tau/100}$，两种估计相减，主项乘 $1-1/p\ge1/2$，从而有 $\gg\sqrt q H_AH_B$ 份带重数的乘积，其迹满足 $p\nmid q+1-N$。若 $p$ 更大，先不去掉额外同余类。因为 $\psi$ 有界，所有计数下界都可按未加权处理。

一个整数 $N\asymp q$ 在所选素数区间内最多有 $O(L/w)=O(k)$ 个不同素因子。选定其中一部分作为 $ab$ 后，$a,b$ 和 $r$ 都唯一。因此重数至多 $2^{O(k)}$。若 $p>q^{\tau/100}$，在去重后再删去 $O(\sqrt q/p+1)$ 个不合要求的整数。由 (4)，两种取法下均剩
$$
                \gg \sqrt q H_AH_B\,2^{-O(k)}
$$
个不同普通群阶。它们满足 $|q+1-N|<\sqrt q$。删去[群阶分拆命题](pair-sampling.md)的至多 $\sqrt q\,2^{-X/8}$ 个例外，仍保持这个下界。剩下的每个整数分拆后，按 $M=ab$ 和最大入选素数 $q^\tau$ 的上界，都有
$$
                D\le N q^{-5/8+4\tau}
                  \le 2q^{3/8+4\tau}
$$
对每个叶块 $D$ 成立。因此必定通过开头的位长检查。

由此得到两种普通迹数量下界，分别为 $\sqrt q\,\exp(-O(L^{1/4}(\log L)^{3/4}))$ 和 $\gg_\tau\sqrt q$。第一种用[旧计数第 6 节](smooth-part.md#6-从群阶到普通曲线同构类)的类数下界，额外的对数损失可吸收。第二种需用下面的平均估计，以免损失正比例。

## 6. 正比例的普通迹对应正比例的曲线

给定固定 $\delta>0$，在 $|t|\le\sqrt q$ 中有至少 $\delta\sqrt q$ 个不同普通迹。证明它们的同构类总数 $\gg_\delta q$。这一步本身不需要 RH。

写 $\Delta=t^2-4q=f_t^2 d_t$，其中 $d_t$ 是基本判别式。由 [Schoof 定理 4.6](https://reneschoof.github.io/cubiccurves.pdf#page=12)及 [Lenstra 第 1 节类数公式](https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=7)，同构类数至少为
$$
                         c_2\sqrt q\, L(1,\chi_\Delta),           \tag{10}
$$
这里 $\chi_\Delta(r)=(\Delta/r)$ 是 Kronecker 符号。实际只需类数和中的本原二元型部分，$|\Delta|\ge3q$。同一个 $d_t$ 在所有普通迹中至多出现十二次。确实，$Z^2-t Z+q$ 的两根的主理想互素，因为 $p\nmid t$。于是 $p$ 分裂，各主理想只可能是两个素理想之一的 $f$ 次幂，生成元最多相差六种单位。

按 [Granville 与 Soundararajan 命题 2.2 式 (2.1)](https://arxiv.org/pdf/math/0206031#page=7)，取 $Q=4q$、$A=16$、$y=(\log Q)^{128}$。除去 $O(Q^{1/8+o(1)})$ 个本原字符后，在 $s=1$ 以素数至 $y$ 的 Euler 乘积替代相应 $L$ 值，相对误差为 $o(1)$。上面的重数界保证只删掉 $o(\sqrt q)$ 个迹。由 $d_t$ 换为 $\Delta$ 时漏掉的 $r>y,\ r\mid f_t$ 的因子对数绝对值和为 $O(\log q/y)=o(1)$。因而保留的迹满足
$$
        \log L(1,\chi_\Delta)=
                 \sum_{3\le r\le y,\ r\ {\rm prime}}\frac{\chi_\Delta(r)}r
                 +O(1).                                           \tag{11}
$$

令 $t$ 在 $|t|\le\sqrt q$ 的全部整数上均匀变化。对奇素数 $r\nmid q$，在一个周期中 $\chi_{t^2-4q}(r)$ 的均值为 $-1/r$。这是因为 $t^2-z^2=4q$ 在模 $r$ 上有 $r-1$ 个解。对 $r=p$ 用绝对值一的上界。不同素数 $r,s$ 的乘积均值由中国剩余定理分解，截断到本区间只多 $O(rs/\sqrt q)$。故 (11) 中素数和的二阶矩为 $O(1+y^2/\sqrt q)=O(1)$，因为对角线用 $\sum 1/r^2$，其余的完整周期项用 $(\sum 1/r^2+1)^2$。取足够大的常数 $C_\delta$，绝对值超过它的迹少于 $\delta\sqrt q/4$。这样原迹集合仍保留至少 $\delta\sqrt q/2$ 个，且在各个迹上 (10) 都是 $\gg_\delta\sqrt q$。相加即证。

## 7. 时间、空间和依赖

点数由 Schoof 算法取得，群阶分拆的时间为 $2^{(1/2+o(1))X}$ 以内，工作位为多项式。每一块最多 $b_\tau$ 位，沿用[任意消去数的分块证明](cyclotomic-blocks.md#2-核算任意消去数及非互素的情况)，在不提供点阶、群阶分解或子群承诺的情形下求最小非负解或判无解。按块的上限统一选参，原域运算位长仍按 $n$ 算。每块代价至多
$$
                  2^{(\sqrt{12}+o(1))\sqrt{b_\tau\log_2 b_\tau}}.
$$
$O(n)$ 个块顺次处理，得到 (1) 和 $2^{O(\sqrt n)}$ 工作位。这里假定[联合窗口算法](joint-windows.md)及所用原稿引理成立。一次算法执行无须使用任何对数密度、素数分布或 RH 的检验。未通过时仍可用一般界。若只希望快速判定能否使用本篇界，运行分拆和位长比较即可。

本篇证明的是通过一种明确检查的输入族。式 (2) 不是对所有输入的时间估计，正比例也不表示比例趋于一。对于任意大素数群阶，仍没有从本篇推出小于 $\sqrt{12}$ 的一般时间主常数。

## 8. 有限核对

[两份素域的试验](../../../../experiments/ec-dlog/research/test_pair_sampling.py)在四种矩阵宽度下穷举种子，按每两个不同的输出位置核验联合分布，再用 408 个目标集合核对遗漏次数和方差。在 $5,7,11,13$ 四个素域上，按曲线、点阶和逐次倍点的零值记录分组，六对域合计 377,280 个满足条件的三元组对都得到不同记录。另对带重数整数做了 6,075 项整除和大小比较。见[记录](../../../../experiments/ec-dlog/research/test_pair_sampling.log)。

[短区间核对](../../../../experiments/ec-dlog/research/test_hasse_products.py)用 10,816 个有序乘积检查先卷积再去重的计数，在 49 个盒中直接核对相同比值和不同比值的对数，另测了 36 个带平移 Poisson 等式、294 个二阶矩周期和 2,700 个有理指数参数。Poisson 等式采用十二个均匀分布卷积的紧支撑样条，按显式尾项作数值比较。见[记录](../../../../experiments/ec-dlog/research/test_hasse_products.log)。

[Lean 文件](../../../../lean/ec-dlog/research/PairSampling.lean)和[十项公理报告](../../../../lean/ec-dlog/research/PairSampling.log)检查了有限二阶矩、未命中集合上界、块的最大公因数估计、式 (9) 的指数与常数换算。有限域几何、解析估计和完整位时间没有在其中形式化。
