# 联合窗口求和与椭圆曲线离散对数

**当前重点是把一般曲线的候选主常数从 $\sqrt{12}$ 继续降低。** [新目标与成本判据](../roadmap/constants.md)列出近期的 $\sqrt{10}$、主目标 $3$ 及后续两档。原四阶段研究材料在下文保留。沿用[原研究稿](../README.md)的一般显式有限域、任意光滑长 Weierstrass 曲线和最小非负解或无解的输出要求。新文件与旧稿及其备份分开保存。[四阶段目标](../roadmap/README.md)列出最初的参数比较。

[研究补充稿，18 页](../output/pdf/elliptic-window-supplement.pdf)整理了主证明和特征二、三的变体。以下为在原研究稿的网值、Tate 展开、公共壳权和正定格高斯和引理下导出的确定性经典最坏位时间。未用 GRH。结果尚待独立复核，不能据此推算具体位长的实际耗时。

| 输入 | 此次时间上界 | 工作位 | 主要依据 |
| --- | --- | --- | --- |
| 任意特征 | $L_q[1/2,\sqrt{12}]$ | $2^{O(\sqrt n)}$ | [短区间递归](joint-windows.md)第 7 节，替换原稿附录 E 的求积 |
| 有合适子域，特征至少五 | $L_q[1/2,\sqrt6]$ | $2^{O(\sqrt n)}$ | [扩大标号域](exterior-labels.md)，子域位长为 $\Theta(\sqrt n)$ |
| 小判别式普通曲线，特征至少五 | $L_q[1/2,\sqrt6]$ | $2^{O(\sqrt n)}$ | [导子上升](cm-ascent.md)，基本判别式小且导子光滑 |
| 特征三 | $L_q[1/2,\sqrt6]$ | $2^{O(\sqrt n)}$ | [三次同时消元](ternary.md)第 1 至 8 节 |
| 特征二 | $L_q[1/2,\sqrt6]$ | $2^{O(\sqrt n)}$ | 二元椭圆稿第 2 节的有理提升与[二元代入](closing.tex) |

[循环核多项式、商同源与子群判定，25 页](../output/pdf/elliptic-kernel-evaluation.pdf)给出独立的计算结果。若特征至少五且给定基点真实阶 $M$，[核多项式](kernel-oracle.md)与[商映射](kernel-velu.md)可用 $n^{O(1)} L_M[1/2,2]$ 候选位时间及 $n^{O(1)}2^{O(\sqrt{\log M})}$ 工作位求值。可取首部和指定位置固定阶的展开。[非约化的字符代数与偶数阶合成](kernel-general.md)不要求 $M$ 与 $p(q-1)$ 互素。[特征幂分量](kernel-primary.md)上的映射和核多项式单点值只需多项式时间。[横向导数](orthogonal-trace.md)能检测每个非零方向。一般输入中要取得阶并区分同一核中不同点的序号，仍不能把上述常数直接计为离散对数的常数。

同一文稿后半给出**一般输入的有解性判定**。在特征至少五时，[平移商](glued-quotient.md)只需曲线与两点，判定 $Q\in\langle P\rangle$ 的候选时间常数为 $2$。[反演判据](order-reflection.md)用同一常数检验给定整数是否恰为点阶。两项均不需要给出整数分解。[共同解的判定](joint-membership.md)对已给共同奇消去数 $M\le4q$、$p\nmid M$、固定行数与未知数个数 $h$ 的系统给出按 $M$ 位长计的 $2\sqrt h$。尚未据此从过大的消去数找回阶或输出所求整数。

[成员测试](../../../../experiments/ec-dlog/research/test_glued_quotient.log)核对 128 次接受和 72 次拒绝。[阶检验](../../../../experiments/ec-dlog/research/test_order_reflection.log)的 71 组中有两组会使只测试原点的做法出错。[共同解检验](../../../../experiments/ec-dlog/research/test_joint_membership.log)含 100 组各行分别可解却没有共同解的例子。[GluedQuotient](../../../../lean/ec-dlog/research/GluedQuotient.lean)核对 20 个命名的代数步骤，未形式化主极化商或二次方程切出嵌入的定理。

核验包括[普通网的校准与展开](../../../../experiments/ec-dlog/research/test_kernel_oracle.log)、[无穷远与重根](../../../../experiments/ec-dlog/research/test_kernel_at_infinity.log)、[任意阶推广](../../../../experiments/ec-dlog/research/test_kernel_general.log)、[特征幂的斜率和](../../../../experiments/ec-dlog/research/test_kernel_primary.log)及[导数秩与正交路径](../../../../experiments/ec-dlog/research/test_orthogonal_trace.log)。[KernelTrace](../../../../lean/ec-dlog/research/KernelTrace.lean)验证了 19 条局部引理，含有重根时的系数分离、二次商方程和部分规范化公式。所用的代数几何与完整算法仍是手写论证。

[倍乘商的短表示与公共壳权的长度，24 页](../output/pdf/elliptic-cones-and-shells.pdf)整理了两项影响一般主常数的计算。前半讨论下标能否缩短，后半计算给表示赋权所需的连续壳号长度。仍保留一般基准 $\sqrt{12}$。

[低维消失阶](shell-orders.md)给出最短表的核空间证据。[高斯整数壳权的射影曲线](shell-geometry.md)把固定模数 $B$ 的最短末序号上界改为 $hD_B$，$D_B=(J_2(B)-(\varphi*\varphi)(B))/16$，并证明高度趋于无穷时的精确增长率。[乘积空间的维数](shell-rank.md)与[嵌套模数](shell-divisors.md)把 $B=5^v$ 等进制的一致下界推进到主算法尺度。这些进制即使每层用最短连续表，完整 $2g$ 层仍按 $Y^{4+o(1)}$ 计费。没有覆盖任意增长的大素数模数，也没有排除跨层算法。

[尖点检查](../../../../experiments/ec-dlog/research/test_shell_geometry.log)包括 5,741,748 个本原列到符号的类。[阶集合与线性方程](../../../../experiments/ec-dlog/research/test_shell_orders.log)和[嵌套模数的分离实例](../../../../experiments/ec-dlog/research/test_shell_divisors.log)另列。[ShellRank](../../../../lean/ec-dlog/research/ShellRank.lean)的 17 条命名引理含无中间域的乘积空间定理、中心和集覆盖和约数链区间，模曲线及渐近论证仍为手写证明。

[双反射与有界锥](centered-cone.md)给出每阶均有限的倍乘商展开。[反射轨道](reflection-orbits.md)说明只靠这两个反射移动边界不能绕开长下标。[三角数阶](triangular-slices.md)更直接地把一整阶写成一个连续常值段与少量约数修正。当 $b\asymp h$ 时，$t^{h(h-1)/2}$ 阶的中央有 $\gg h^2$ 个非零系数，对其中每个系数，满足原能量与 Laurent 指数方程的所有整数表示都需要 $|k|\ge bh/8$。它允许跨轨道相消。对单射换元的计数仍要求逐个保留各商的能量。[逐项检查](../../../../experiments/ec-dlog/research/test_centered_cone.log)、[轨道测试](../../../../experiments/ec-dlog/research/test_reflection_orbits.log)、[整阶测试](../../../../experiments/ec-dlog/research/test_triangular_slices.log)和 [26 个局部引理](../../../../lean/ec-dlog/research/CenteredCone.lean)记录支撑计算。这个限制没有给一般算法的时间下界。

[共用总次数](common-energy.md)时，四个商就能用短下标覆盖全部非零位置，代价是允许负次数和离开锥。保留原锥时，有非零系数需要 $Y^{3/2}$ 长度。在 $d=p^a$ 时，若对相同下标循环不变地赋权且不除以 $p$，仍有某些系数强制全部下标同时达到 $Y^2$ 量级。[短表示检验](../../../../experiments/ec-dlog/research/test_common_energy.log)覆盖 210,801 个系数，[对角卷积](../../../../experiments/ec-dlog/research/test_diagonal_cones.log)核对 72 个对角位置。[Lean 源码](../../../../lean/ec-dlog/research/CommonEnergy.lean)含四平方定理到四个三角数的推论、配方、下界及轨道计数的局部步骤。尚未恢复短表示的全部权重。

[短自同态与椭圆曲线的消去关系，24 页](../output/pdf/elliptic-short-endomorphisms.pdf)给出一类包含大素域的特例。[短乘积引理](short-sections.md)用至多五个普通网的乘积张成任意给定的齐次权空间，要求 $p\nmid k$ 和足够大的基点阶。[一重零点](short-endomorphism.md)使 $[a]-[b]\alpha$ 的两个倍乘商分别出现在两个加数内。若该关系消去两个点且微分非零，$|a|,|b|\le q^\rho 2^{O(\sqrt n)}$，且 $\alpha$ 已有低次数的显式表达，则候选常数为 $\sqrt{12\rho}$，取得关系的费用另算。

[小判别式搜索](cm-orders.md)及[同源图上升](cm-ascent.md)不要求已知自同态。对 $p\ge5$ 的普通曲线，若基本判别式绝对值至多 $B=2^{C\lceil\sqrt n\rceil}$ 且实际导子为 $B$ 光滑数，可连同搜索取 $c\le\sqrt6$。普通 $j=0,1728$ 的扭曲均在其中。[圆分块保留两个坐标](cm-cyclotomic.md)还允许检查 $\nu^h=\pm\pi$，得到更小的特例。第三部分末节说明，基点阶很大且实际序判别式很大时，原曲线上的单个低次关系不足以改进一般界。

[原点的形式群律](cm-formal.md)把小判别式模型上的搜索从按特征收费的域分解改成 $2^{O(\sqrt n)}$。当 $f_\pi$ 相应的整份素数幂也小，[直接上升核](cm-image.md)可一次上升多层，部分上升后的导子恰为 $\gcd(f_E,f_\pi/m)$。[已知整数块的理想指标](cm-blocks.md)给出最大互素块为 $q^\rho 2^{O(\sqrt n)}$ 时的常数 $\sqrt{6\rho}$，已知完全分解时只用看最大素数。取得分拆的代价另加。这三项有[重构](../../../../experiments/ec-dlog/research/test_cm_formal.log)、[像群](../../../../experiments/ec-dlog/research/test_cm_image.log)、[理想与分量](../../../../experiments/ec-dlog/research/test_cm_blocks.log)验证及 [22 个 Lean 引理](../../../../lean/ec-dlog/research/CMArithmetic.lean)。

[截面展开](../../../../experiments/ec-dlog/research/test_short_sections.log)、[原点与仿射分母](../../../../experiments/ec-dlog/research/test_cm_orders.log)、[扩域核](../../../../experiments/ec-dlog/research/test_cm_extension.log)、[导子上升](../../../../experiments/ec-dlog/research/test_cm_ascent.log)及[圆分块](../../../../experiments/ec-dlog/research/test_cm_cyclotomic.log)分别有固定小例。该组的 [Lean 模块](../../../../lean/ec-dlog/research/CMRelations.lean)核对了二十一条局部引理。截面张成、同源图、复杂度及完整算法仍属手写候选证明。

[周期和、未知点阶与平移投影，22 页](../output/pdf/elliptic-periodic-probes.pdf)给出**条件归约**。[两个周期和](periodic-probes.md)把未知阶的困难化成检测异常约数。[交错幂矩](divisor-probes.md)可以同时恢复多个约数。若只需一个真因子，[最小异常约数法](isolated-probes.md)只要一组长窗口和 $p^{n+2}$ 精度。剩下的[卷积三次项](cubic-convolution.md)尚无足够快的一般算法。若该项相对二次窗口的额外开销不超过 $n^{(5/8+o(1))d}$，则够用的时间主常数为 $3$。原稿及既有的 $\sqrt{12}$ 一般候选界保留。

同一文稿的第五至七部分给出[平方和与平移投影](theta-projection.md)。对已知的奇阶 $M$，若 $p\ge5$、$(M,p(q-1))=1$，可以用[普通网的一阶系数](theta-jets.md)按候选时间常数 $2$ 选出一个恰在整个子群上有一重零点的截面。[除掉原点的一重零点](theta-difference.md)以后才成为判定解的权。对这类正则商的大批求和还没有达标代价。[小例](../../../../experiments/ec-dlog/research/test_theta_projection.log)含 $844$ 个平移、$1\,688$ 个独立有理函数对照和 $340$ 个对数导数。[Lean](../../../../lean/ec-dlog/research/ThetaProjection.lean)的 16 条命名引理覆盖代数恒等式与特定路径的限制。

[约数恢复](../../../../experiments/ec-dlog/research/test_divisor_probes.log)、[短周期](../../../../experiments/ec-dlog/research/test_periodic_probes.log)、[短数位](../../../../experiments/ec-dlog/research/test_cubic_convolution.log)、[频率支撑](../../../../experiments/ec-dlog/research/test_polar_support.log)与[稀疏层](../../../../experiments/ec-dlog/research/test_isolated_probes.log)为固定小例。[DivisorProbes](../../../../lean/ec-dlog/research/DivisorProbes.lean) 和 [IsolatedProbes](../../../../lean/ec-dlog/research/IsolatedProbes.lean) 合计 33 个命名引理。另有一个[进位反例](carried-shells.md)说明处理上下两段时直接共用权表有误，[全部二十五个标签](../../../../experiments/ec-dlog/research/test_carry_feedback.log)可逐一核算。

[按消去数求和与小嵌入度配对，15 页](../output/pdf/elliptic-pairings-and-short-characters.pdf)在任意特征下给出 $c\le2$ 的候选特例。[乘法字符和](short-characters.md)的主项只看消去数位长，[多项式分解和扩域构造](split-fields.md)的指数只看素域位长。[按每条曲线计算的上界](large-pairings.md)对迹零模型至多留下 $q^{1/2+o(1)}$ 个基点，迹二模型至多留下 $q^{2/3+o(1)}$ 个，其余基点上的每个目标都能处理。对固定基点，两类曲线均至多留下 $q^{1/2+o(1)}$ 个目标。更一般的结论只处理短块及小嵌入度分量，零错误期望时间另列。见[分量小例](../../../../experiments/ec-dlog/research/test_short_characters.log)、[曲线小例](../../../../experiments/ec-dlog/research/test_large_pairings.log)以及 [17 项代数引理](../../../../lean/ec-dlog/research/ShortCharacters.lean)和 [17 项配对与计数引理](../../../../lean/ec-dlog/research/LargePairings.lean)。一般曲线的最坏常数不变。

[共用平方根的两张点表](overlap-fibres.md)在 $p\ge5$、$\log_2p=O(\sqrt n)$ 时，给出**每条曲线**的零错误随机候选算法，期望时间常数 $\sqrt6$，工作位 $2^{O(\sqrt n)}$。[确定性选择结点](fibre-centre.md)后，[预备额外的列](dense-fibres.md)使 $2n$ 位随机选择的失败率至多 $2^{-2s}$，$s=\lceil\sqrt n\rceil$。同一输入长度存在 $9n$ 位通用辅助串，给定该串可确定性计算。另有[强假设](overlap-seeds.md)和[较弱电路下界假设](dense-fibres.md#4-只需对多项式大小的电路命中一次)下的一致确定性结论。无条件的一致最坏时间仍按上表及各项专门条件判断。[七个有限域](../../../../experiments/ec-dlog/research/test_overlap_fibres.log)、[两两独立试验](../../../../experiments/ec-dlog/research/test_overlap_seeds.log)及 [Lean 局部证明](../../../../lean/ec-dlog/research/OverlapFibres.lean)核对所列步骤。改进后的[加性映射与混合矩](../../../../experiments/ec-dlog/research/test_dense_fibres.log)和 [Lean](../../../../lean/ec-dlog/research/DenseFibres.lean)另列。

[把大值集合的长度单独估计](four-sevenths.md)和[两次应用](nested-blocks.md)改进了下文的无条件计数。对每个充分大的域，按最大块位长排序，至少 $q\exp(-O((\log q)^{1/8}(\log\log q)^{7/8}))$ 个普通同构类可取 $c\le\sqrt3$。对几乎所有素域和素数平方域，另有 $q^{1-o(1)}$ 个普通类的候选时间为 $L_q[16/49,O(1)]$，工作位为多项式。两项均逐条验收，均未覆盖素数群阶的一般情形。[程序](../../../../experiments/ec-dlog/research/test_four_sevenths.py)和[本地记录](../../../../experiments/ec-dlog/research/test_four_sevenths.log)检验了 20,005 组参数、幂和与频率覆盖等。[Lean](../../../../lean/ec-dlog/research/FourSevenths.lean)核对了 17 条局部不等式与指数换算。核心的显式均值定理与渐近论证仍依赖文献和手写证明。

[三重指数和与分块检查](three-quarter.md)给出逐域的候选界。每个充分大的域中至少 $q\,2^{-O(n^{1/4}(\log_2 n)^{3/4})}$ 个普通同构类可取任意固定 $c>\sqrt3$。按最大叶块位长所作的分位数估计可取 $c\le\sqrt3$，不需要 RH 或 GRH。这里采用[逐对分拆](pair-sampling.md)，在[此前的估计](hasse-products.md)上将大约数从接近 $q^{5/8}$ 提高到接近 $q^{3/4}$。不改变任意曲线的最坏常数。

[曲线的 j 不变量与显式提取器](invariant-sampling.md)给出另一个计数。在[固定宽度的无零带条件](auxiliary-orders.md)下，每个大域中 $c<1.35$ 可覆盖固定正比例的同构类。对几乎所有素域和素数平方域，同一条件下的任意固定 $c>0$ 都可取依赖于 $c$ 的正比例。无零带只用于计数。两项新证明中的参数与有限恒等式有 [Lean 的 14 个引理](../../../../lean/ec-dlog/research/HasseThreshold.lean)和[小域与参数检查](../../../../experiments/ec-dlog/research/test_hasse_threshold.log)。

[群阶分拆与短区间内的曲线数，35 页](../output/pdf/elliptic-orders-and-short-intervals.pdf)另给出[几乎所有素域和素数平方域的分块界](dense-blocks.md)。在其中至少 $q\exp(-(2/5+o(1))(\log q)^{2/5}(\log\log q)^{3/5})$ 个普通类上，只需 $L_q[2/5,O(1)]$ 时间和多项式工作位。若另加 $\zeta(s)$ 在 $\Re s>11/12$ 无零的条件，[更多阶的独立性](polynomial-blocks.md)给出 $q^{1-o(1)}$ 个可用固定多项式时间处理的普通类。前者不需 RH 或 GRH。两项允许例外域，普通类数也没有声明达到正比例。[有限核验](../../../../experiments/ec-dlog/research/test_dense_blocks.log)包括四份输出的联合分布。

[分开选择参数域和标号域](exterior-labels.md)进一步允许 $q=k_0^h$ 且 $L_0=\lceil\sqrt n\rceil+h+\lceil\log_2 k_0\rceil=o(X)$，在 $2^{O(L_0)}$ 工作位下得到 $c\le\sqrt6$ 的逐条候选证明。[单根子式](pencil-minor.md)给出至多 $d^2(d^2-1)/2$ 个坏截面的界。[六束截面](../../../../experiments/ec-dlog/research/test_pencil_minor.log)和[七张表](../../../../experiments/ec-dlog/research/test_exterior_labels.log)分别核对坏值和扩充标号后的点迹。

[公共壳权的最短前缀](shell-cutoff.md)给出十五个有限系统的可核验证据及坐标数增加时的下界。合并进位时必须按原整数输出计数，目前还没有据此降低一般主常数。

[本原标签及最短向量](primitive-shells.md)允许换成任意正定整数值格、合并数位或对标签做自同构。在所列的完整提升和逐个重排计费下，模群指数乘重排数至少为 $Y^{4-o(1)}$。这限制了利用模群指数所作的估计，不能推出任何最短前缀都需要这个长度。[Lean](../../../../lean/ec-dlog/research/PrimitiveShells.lean)和[有限格表](../../../../experiments/ec-dlog/research/test_primitive_shells.log)分别检查局部推理与实例。

[正权高斯和的限制](positive-windows.md)给出逐点逼近和精确零点两种模型的下界。前者允许任意交叉项，每组有 $O(\sqrt n)$ 个辅助整数、逐点误差 $2^{-n}$ 时，组数至少为 $n^{(3/4-o(1))d}$。[Lean](../../../../lean/ec-dlog/research/PositiveWindows.lean)覆盖二次外推和计数等步骤。带符号方法仍可继续研究。

[两短坐标的斜带](affine-strips.md)允许任意域中的几何权和有界次多项式权，证明在逐项恢复长半轴、坐标范围 $W\le Y^{2-\epsilon}$ 时，每个轴至少需要 $\Omega_\epsilon(\log Y)$ 个完整斜带。它没有排除二次相位或跨轴合算。[Lean](../../../../lean/ec-dlog/research/AffineStrips.lean)和[有限检查](../../../../experiments/ec-dlog/research/test_affine_strips.log)核对局部步骤。

[素数幂留数](frobenius-residue.md)把 $\log p=O(\sqrt n)$ 时一般连接族的独立重算项降为 $Y^{6+o(1)}$。在特征三、五、七的同时有理提升中，重算项可取 $Y^{4+o(1)}$。两项均未改变主求和的时间常数。[Lean](../../../../lean/ec-dlog/research/FrobeniusResidue.lean)覆盖环上的单根公式与逐位替换，[小例](../../../../experiments/ec-dlog/research/test_frobenius_residue.log)逐阶对照七个有限域。

[由总迹分拆整数块](cyclotomic-blocks.md)对满足递推关系的扩域点数给出 $c\le\sqrt{12\varphi(M)/M}$ 的上界，通过二次域检查时可再降为 $\sqrt{6\varphi(M)/M}$。判据涵盖任意基点和目标，不要求输入底域模型。[Lean](../../../../lean/ec-dlog/research/CyclotomicBlocks.lean)证明欧拉函数界和非互素递归，[固定核对](../../../../experiments/ec-dlog/research/test_cyclotomic_blocks.log)包括 3,290 个分块。

[光滑部分和曲线数量](smooth-part.md)给出每个足够大的有限域上两项可检测的群阶条件，计算和计数无需 GRH。在 $c=3$ 的预算下，第二项条件选出 $q\,2^{-(1/48+o(1))X}$ 个普通同构类。对通过的曲线可取任意两点。[小例](../../../../experiments/ec-dlog/research/test_smooth_part.log)核对约数重数、迹和类数。采用新预印本时可得到更强的计数，依赖单列。

[几乎所有素域和素数平方域](short-intervals.md)把同一检查延伸到超过 $\sqrt q$ 的光滑部分，给出域的例外集上界。在多项式工作位下，经检查可取 $\log_2 T=o(X)$ 的普通同构类至少有 $q^{1-o(1)}$ 个。该结论仍未覆盖每条曲线。[参数与积分核对](../../../../experiments/ec-dlog/research/test_short_intervals.log)覆盖临界点、重数和 Fourier 变换。

[把 Frobenius 用作标量进制](frobenius-digits.md)给出一批特征不限的输入。若 $j$ 不变量所在最小子域的位长为 $O(\sqrt n)$，则可取 $c\le\sqrt6$。同一批点的多次 Frobenius 平移只需 $O(\sqrt n)$ 个横坐标，可处理非平凡扭曲。[Lean](../../../../lean/ec-dlog/research/FrobeniusDigits.lean)和[小例](../../../../experiments/ec-dlog/research/test_frobenius_digits.log)核对形式二次环、分块和扩域判零。

[每个指定域上除少量同构类外的界](ulmer-oracle.md)把[Ulmer 截面与专门化](ulmer-specialization.md)、[Fermat 参数的共同开根](hermitian-lifting.md)和[短关系格恢复](relation-oracle.md)合在一起。若 $p\ge5$，$q=p^m$，$2^{v_2(m)}\log_2 p=O((n\log_2 n)^{1/4})$，则有 $c\le\sqrt6$ 的候选证明，至多排除 $O(q\,2^{-40\sqrt n})$ 个同构类。这允许 $j$ 生成整个域，逐条曲线检验，不以群阶因子作前提。[Lean 代数](../../../../lean/ec-dlog/research/HermitianLift.lean)与[关系格引理](../../../../lean/ec-dlog/research/RelationOracle.lean)只覆盖其中一部分。

[含线性项的截面](projective-orbits.md)与[二次共轭的连接](reciprocal-orbits.md)对有非零有理二扭点的曲线放宽了域的条件。若 $p\ge5$ 且 $\log_2 p=O(\sqrt n/\log_2 n)$，则不再限制扩张次数的二进赋值，同样有 $c\le\sqrt6$ 的候选界与 $O(q2^{-40\sqrt n})$ 的例外数。[Lean](../../../../lean/ec-dlog/research/ProjectiveRoots.lean)核验七条代数引理。[根表](../../../../experiments/ec-dlog/research/test_projective_orbits.log)与[共轭和退化](../../../../experiments/ec-dlog/research/test_reciprocal_orbits.log)共二十组有限核对。

[同时编码三根的点表](affine-cubic.md)在 $p\ge5$ 且 $\log_2p=O((n\log_2n)^{1/4})$ 时去掉全部扩张次数和二扭点条件。每个域上仍有 $c\le\sqrt6$ 的候选界，至多 $O(q2^{-40\sqrt n})$ 个例外同构类。若 $q\equiv1\pmod3$ 或有非零有理二扭点，允许 $\log_2p=O(\sqrt n)$。其余情形还可用 $3^{v_3(m)}\log_2p=O(\sqrt n)$。[核对](../../../../experiments/ec-dlog/research/test_affine_cubic.log)包括十张表各两种扭曲、三组二阶矩及四次有理函数检查。[Lean](../../../../lean/ec-dlog/research/AffineCubic.lean)覆盖坐标差、曲线方程和方差估计等十一条引理。

[三循环的二次插值](quadratic-cubic.md)补上 $q\equiv2\pmod3$ 且没有非零有理二扭点的剩余情形。合并后的候选结论为 $p\ge5$、$\log_2p=O(\sqrt n)$ 时，逐域至多 $O(q2^{-40\sqrt n})$ 个同构类需要回退，其他同构类的任意两点可取 $c\le\sqrt6$。这里用的是单分支覆盖、阶为素数的平移和一个可变对合。[有限测试](../../../../experiments/ec-dlog/research/test_quadratic_cubic.log)含十六张根表、三组覆盖统计和六个结点分支，[Lean](../../../../lean/ec-dlog/research/QuadraticCubic.lean)覆盖十条局部恒等式。

[有合适子域时逐条保证](trace-pencil.md)去掉部分域上的全部例外曲线。令 $s=\lceil\sqrt n\rceil$。若 $p\ge5$，$\mathbb F_q$ 有子域 $\mathbb F_k$ 满足 $4s\le\log_2 k\le C s$（固定 $C$），则对**每条曲线**得到 $c\le\sqrt6$ 的候选证明。[两个整数球](ball-selection.md)控制逐列选点的失败率，[交比方程](cross-ratio-table.md)和[子域字符和](subfield-expansion.md)先处理有非零有理二扭点的曲线。最后一种根排列使用[超平面束搜点](pencil-search.md)与矩阵乘积迹为零的条件。[Lean](../../../../lean/ec-dlog/research/SubfieldSelection.lean)覆盖十三条局部引理，[整球](../../../../experiments/ec-dlog/research/test_ball_selection.log)、[交比](../../../../experiments/ec-dlog/research/test_cross_ratio.log)、[不可约性](../../../../experiments/ec-dlog/research/test_pencil_search.log)和[完整根表](../../../../experiments/ec-dlog/research/test_trace_pencil.log)分别有小规模核验。

[主常数研究稿，29 页](../output/pdf/elliptic-constants-and-frobenius.pdf)给出一般判据、Frobenius 进制、短关系格、三种根排列、共同开根和五轴重算的推导。第六、七部分处理换格限制和斜带下界。上述射影表、仿射与二次插值以及子域选点是此稿之后的进展。

[点表与子域续稿，49 页](../output/pdf/elliptic-tables-and-subfields.pdf)把逐域的例外计数和有合适子域时的逐条保证分开叙述。第 14 页演算出现零列的例子，第 20 页列出三组实际覆盖数，第 36 至 48 页给出新点表与抽样方法，最后一页说明核验边界。可在根目录用 `python3 -B research/build_tables.py` 重新编译。

## 第一阶段的计算

在 $X=\sqrt{n\log_2 n}$、$d\sim c\sqrt{n/\log_2 n}$ 时，原稿固定一组尺度后的高维求积开销为 $n^{(1/4+o(1))d}$。现在用半整数频率作 Fourier 展开，再同时把全部倒数外推成短几何和。对这些新整数区间作有理公共壳权递归，增添 $O(d\log\log n)$ 个轴，保持总维数为 $O(\sqrt n)$。因此固定一组尺度只需 $2^{O(\sqrt n)}$ 时间，原先每个窗口的二进尺度选择仍要计入。

在一般曲线的低空间实现中，每次原域插值先消去大系数，保留原来的 $Y^{2+o(1)}$ 个节点与 $Y^{4+o(1)}$ 组低层频率。重算为 $Y^{12+o(1)}$，其中 $\log_2 Y=(1/c+o(1))X$。两项一起给出

$$
 \log_2 T\le \big(\max\{6/c+c/2,\ 12/c\}+o(1)\big)X.
$$

取 $c=\sqrt{12}$，两项正好相等。对应原先的[目标判据](../../../../lean/ec-dlog/roadmap/ConstantFour.lean)，这里 $\delta=0,\ \varepsilon=1/4$，故 $\delta+9\varepsilon=9/4>3/4$。在特征二、三，两种加性消元分别使同一曲面上的所有输入点可同时有理提升。系数按 Frobenius 分块后，费用变为 $\max\{3/c+c/2,\ 6/c\}$。

## 可核验材料

| 文件 | 覆盖范围 |
| --- | --- |
| [ShortWindow.lean](../../../../lean/ec-dlog/research/ShortWindow.lean) | 共同修正域、单层展开和半径界、末层整数球 |
| [HalfGrid.lean](../../../../lean/ec-dlog/research/HalfGrid.lean) | 带符号 Poisson 公式、半整数频率截断、几何和与解析延拓 |
| [TernaryProjection.lean](../../../../lean/ec-dlog/research/TernaryProjection.lean) | 特征三的投影、代数消元、初值选择和有理参数化 |
| [WindowCost.lean](../../../../lean/ec-dlog/research/WindowCost.lean) | 两种成本模型的常数与 $L$ 记号换算，以位成本假设为输入 |
| [test_windows.py](../../../../experiments/ec-dlog/research/test_windows.py) | 精确有理双层递归、频率公式和相关窗口的两次外推 |
| [test_ternary_lift.py](../../../../experiments/ec-dlog/research/test_ternary_lift.py) | 普通及超奇异曲线上的有理提升和端点恢复 |
| [test_ternary_cone.py](../../../../experiments/ec-dlog/research/test_ternary_cone.py) | 三次幂 Laurent 展开、系数共轭与漏掉共轭的对照 |

没有将一般输入到最终位时间的整条证明形式化。原稿附录 C 的完整数值算法、附录 E 的模形式引理、特征三的双端点精度处理等仍需手工复核。各脚本使用固定小例，不执行实际规模上的搜索。

## 新增结果与范围

[普通椭圆曲线的配对点与生成表](../output/pdf/ordinary-pairings-and-generators.pdf)（21 页）汇集了自配对、平移表及二元域的两极点覆盖。第 1 至 11 页给出按每条曲线分别计数的例外基点界，第 12 至 16 页在满足联合轨道条件时处理整个分量，第 17 至 20 页给出完整参数搜索和手算例子。第 21 页列出删点引理、验证条件及乘法群前提。

[从一张点表到椭圆评价行列式的幂和](../output/pdf/elliptic-subset-moments.pdf)（18 页）把单表归约、迹分组、颜色展开和任意特征的素数幂重构放在一起。第 3 页有一例说明平移怎样排除额外子集。第 13 至 17 页给出固定正偶数次幂和的位时间证明。判零所需的大幂次仍是未解环节。[TraceEnergy.lean](../../../../lean/ec-dlog/research/TraceEnergy.lean)检查了公共零阶、精度与幂零理想的局部乘积引理。

- [两张 Frobenius 图上的插值与小特征超奇异曲线](../output/pdf/frobenius-graphs-and-supersingular.pdf)（18 页）给出任意素数 $p$ 下的候选上界 $(p+m)^{O(1)}$。输入域为 $\mathbb F_{p^m}$，覆盖该域的乘法群及全部超奇异椭圆曲线。这里按 $p$ 的数值计时。因而当 $\log p=O(n^{1/3}(\log n)^{2/3})$ 时达到第二阶段，当 $p\le n^{O(1)}$ 时为多项式。大素域与一般普通曲线仍未解决。
- [证明源稿](frobenius-graphs.md)第 1 至 3 节给出不依赖特征的局部重数界。第 4 至 9 节将用户二元乘法群参考稿中的投影比较推广到奇特征。[扩域生成集](transfer.md)第 1 至 6 节与[删点生成引理](modular-generators.md)作为附录收入新稿。第 10 节还覆盖 $j\in\mathbb F_p$ 且各相关素因子的嵌入度分别较小的普通曲线。这里的推导没有整条形式化。
- [插值核对](../../../../experiments/ec-dlog/research/test_graph_interpolation.log)验证了两张有公共乘子的幂表和一次环绕进位。[奇特征关联矩阵](../../../../experiments/ec-dlog/research/test_odd_incidence.log)在三个缩尺系统上核对了精确的整数 Gram 矩阵、模平方范数及已知幂表的投影比例。两项分别检验，未按证明的保守参数执行完整算法。
- [定义域变化时的模参数化](effective-transfer.md)给出普通曲线生成集的显式预处理界。写 $q_0=|\mathbb F_p(j(E))|$。当 $q_0\le n^{2/9-\epsilon}$ 时，若每个相关素因子的嵌入度均不超过第二阶段预算，可得相同预算内的离散对数算法。第 7 节还处理自同态环导子只含小素因子的情形。[小例](../../../../experiments/ec-dlog/research/test_effective_transfer.log)检查奇异平面模型上的 96 个除子，以及有限点表向有理映射的重建。
- [平移范数原像](shift-norm.md)把任意奇数阶分量的全部读数统一归约为一次式 $X-x(P)$ 的范数原像在指定横坐标上的判零。约分后的映射次数恰为 $\lfloor(r+1)/4\rfloor$，尚无第二阶段快速读数。[Lean](../../../../lean/ec-dlog/research/ShiftNorm.lean)覆盖除子阶数表和二进制还原，[固定小例](../../../../experiments/ec-dlog/research/test_shift_norm.log)覆盖 222 个奇数阶子群。
- [平移范数的线性方程](linear-shift.md)允许任意奇消去数 $M$，不需要真实点阶。求解空间上的四个局部泛函是否恒零即可读出一个二进制位。每次只追加一行做秩比较。[清分母矩阵检验](../../../../experiments/ec-dlog/research/test_linear_shift.log)覆盖九种特征的 60 个矩阵及 370 个读数，包含非一维核和导数读数。展开矩阵仍有 $\Theta(M)$ 列。

- [输入基点的自配对](self-tate.md)覆盖每一条奇特征迹二曲线。试除到 $Y$ 后，除比例至多 $2\log_2(q-1)/Y$ 的基点外，对所有目标的候选位时间和工作位均为 $(p+m+Y)^{O(1)}$，允许 $j$ 生成整个输入域。若剩余群阶无平方因子则覆盖全部基点。[小域逐点比较](../../../../experiments/ec-dlog/research/test_self_tate.log)也包括自配对失败及错误目标的排除。

- [输入点横坐标上的平移表](translated-points.md)允许普通曲线有任意迹和任意 $j$。若除去特征及小素数后各素因子的嵌入度均至多 $(1/2-\epsilon)\log_2 q$，每条曲线均得到比例为 $1-O(n/Y+n^2 q^{-\min(\epsilon,1/4)})$ 的快速基点保证，目标点任意。更一般的界见该文式 (1)、(10)。[小例](../../../../experiments/ec-dlog/research/test_translated_points.log)包括自配对在全部有理三扭点上退化的例子。

- [有限域函数判零与配对矩](miller-moments.md)给出小特征上少变量多项式长幂乘积之和的确定性判零法。可以找到非零矩，并在线性支撑规模内恢复稀疏函数。第 3 节把扩域 Tate 配对写成这一形式。[检验](../../../../experiments/ec-dlog/research/test_miller_moments.log)包括 525 个矩及 15 次少支撑恢复。一般的非零矩还没有直接给出非零函数值的位置。

- [按子域坐标找配对点](sliced-pairings.md)第 1 节用一个非零矩逐个选定参数。若每个坐标来自大小为 $p^a$ 的子域，找点只比判零多一个 $p^a$ 因子和多项式开销。第 3 节给出两极点模型中坐标数的上界。[检验](../../../../experiments/ec-dlog/research/test_sliced_pairings.log)覆盖 204 个纵坐标根、26 次配对和点迹比较、16 步切片。

## 已覆盖的特殊族

- [迹为三的二元曲线](trace-three.md)在 $m=2^{2^j}$ 时覆盖每一条该迹的模型。在第二阶段预算下，除比例至多 $q^{-1/2+o(1)}$ 的基点外可处理所有目标，且可检查基点是否通过。第 5 节另给出多项式时间参数和非一致推论。[检验](../../../../experiments/ec-dlog/research/test_trace_three.log)包括 94 个相容配对点以及 158 个素数方向。

- [普通二元曲线的两极点覆盖](ordinary-orbits.md)按一对系数的联合 Frobenius 轨道维数构造扩域点群生成表。第 5 节给出一族具有 $2^{\Omega(m^{2/3})}$ 个完整定义域 $j$ 的例子。通过检查的嵌入度分量可以对全部基点求解。曲线数量只针对生成表界。[八组核验](../../../../experiments/ec-dlog/research/test_ordinary_orbits.log)含两个非循环奇数阶分量。
- [两极点参数的完整搜索](orbit-search.md)可在联合维数上限 $h$ 内准确计数全部有序分解，时间为 $(2+d+s+h)^{O(h)}$，找一对见证的时间另乘 $2^s$。同一笔记还给出这类构造所能覆盖的 $j$ 数量上限。[检验](../../../../experiments/ec-dlog/research/test_orbit_search.log)包含 19 个二进提升方程及 959 组轨道条件。
- [任意二元域上的超奇异曲线](../output/pdf/binary-supersingular-generators.pdf)已有一份八页的独立研究稿。[同源商构造](modular-generators.md)对所有扩域次数给出确定性多项式时间的点群生成集。结合二元乘法群参考稿的定理 1.1，任意两点的离散对数也达到确定性多项式时间。无需输入点阶或群阶分解。[六组检验](../../../../experiments/ec-dlog/research/test_modular_generators.log)覆盖 132 个带标记点的同源商。生成集证明与乘法群算法的依赖分开。
- [加性多项式方法](supersingular.md)是较早的独立构造，适用于小维 Frobenius 轨道，例如扩域次数 $m=2^u-1$。[七组算例](../../../../experiments/ec-dlog/research/test_supersingular.log)检查了辅助曲线和生成性。
- [可从群阶提取的短消去数](short-orders.md)给出普通曲线上的 $L_q[1/3,O(1)]$ 特殊族。算法自己提取所需分块，在估计素域上相应曲线族的数量时另用 RH。这些族允许有超出直接试除范围的素因子。

## 第二阶段的切入点

要达到 $L_q[1/3,O(1)]$，当 $d\asymp(n/\log n)^{2/3}$ 时，需要把各项对数代价同时控制在 $O(\sqrt d\log n)$ 内。仅剪除尺度组合仍会留下随 $d$ 单指数增长的格计算和代数分支。以下为独立探索，不作为第一阶段的证明依据。

- [无分组的单张点表](uncolored.md)用多项式个平移消除每张数位表恰选一项的限制。只求单表中 $d$ 元子集的点和，并容许多解时给出任意值。适用任意特征和点阶。[固定检验](../../../../experiments/ec-dlog/research/test_uncolored.log)在 11,160 次查询中包含 51 个多解实例，96 次完整读数均恢复正确结果。[Lean](../../../../lean/ec-dlog/research/Uncolored.lean)核验平移、进位和绕回的算术。
- [椭圆评价矩阵幂和](elliptic-moments.md)给出小特征的算法，[整数矩和素数幂提升](integer-moments.md)推广至任意输入特征。在单表参数下，可在第二阶段预算内同时求全部 $d$ 列子式的任意固定正偶数次幂和。判零所需的 $q-1$ 次幂通常超出该范围。[几何与矩检验](../../../../experiments/ec-dlog/research/test_elliptic_moments.log)和[素数幂检验](../../../../experiments/ec-dlog/research/test_prime_power_jets.log)分别检查评价子式、矩重建和局部展开。
- [点和的射影坐标](projective-moments.md)将结论扩展到任意特征的同次矩，保留点和为原点时的非零尺度。[检验](../../../../experiments/ec-dlog/research/test_projective_moments.log)包括 20,280 次齐次比较。相反方向，[子式交比](minor-ratios.md)说明即使任给非零点对权，长表中的低次幂仍可能有至少 $q^{1/4-o(1)}$ 个不同的非零值。[检验](../../../../experiments/ec-dlog/research/test_minor_ratios.log)覆盖 1,424 个带权交比。
- [平衡加法树上的射影矩](addition-moments.md)允许给每个点和选另一种非零尺度，在任意特征把全部 $d$ 元子集的 $h$ 次矩计算降到表长、$d,h,\log q$ 的多项式时间。也可以计算由少数 Frobenius 幂组成的高次矩。第 5 节给出保留唯一命中所需的分离项数下界。[检验](../../../../experiments/ec-dlog/research/test_addition_moments.log)包括 684 对点及 1,005 个矩。[Lean](../../../../lean/ec-dlog/research/AdditionMoment.lean)检查矩合并、原点读数和区间的三角矩阵论证。
- [逐项倒数和一次扰动](reciprocal-rank.md)的秩下界针对先分离左右数位、再逐项表示倒数的方案。给出方阵情形准确的缺秩判据。[小例](../../../../experiments/ec-dlog/research/test_reciprocal_rank.log)检查 11,661 个方子矩阵。
- [小对称矩阵和对角系数](principal-readout.md)用 $d$ 阶对称矩阵表示 $2^d$ 个候选下标，位移秩至多二。所有等阶子式的奇异性都有点和判据。还给出等价的多元系数和只有一个可能射影解的齐次方程组。[检验](../../../../experiments/ec-dlog/research/test_principal_readout.log)核对了 20,634 个方子式及 271 次带权系数提取。逐个主子式仍要 $2^d$ 次检查。
- [局部展开乘积](local-product.md)把任意 $d$ 组选择的点和问题转成模 $u^{3d+1}$ 的一次级数乘积和固定线性投影。保留重复点及原点。标量表可在第二阶段预算内构造，求解所有选择的步骤仍待改进。[固定检验](../../../../experiments/ec-dlog/research/test_local_product.log)覆盖 1,653 组选择和四张插值表。
- [系数投影 Lean 文件](../../../../lean/ec-dlog/research/CornerProjection.lean)和[报告](../../../../lean/ec-dlog/research/CornerProjection.log)覆盖多元多项式角点、有限域上投影的核与唯一命中时的读数，以及局部展开中的截断整数界。
- [平移差分](orbit.md)给出线性方程和压缩行列式判据。[平移范数](shift-norm.md)转用有理函数的一次式原像。[进位与稀疏矩](packing.md)分析了整数盒方法与一般布尔计数之间的联系。

- [有限域差值幂的分组求和](trace-difference.md)用迹分组的碰撞重数消去公共因子。在固定小特征及无换序符号时，对有界整数向量内积给出的差值幂，求和的维数开销为 $2^{O(\sqrt d)}$。第 6 节处理调整过的单个 Tate 网值，长截断及相关网值的乘积仍有额外成本。[检验](../../../../experiments/ec-dlog/research/test_trace_difference.log)重建了 55 组多项式，并比较 243 组 Tate 展开。
- [Cauchy 线性式与逐位置取系数](cauchy-probes.md)利用整数内积的奇偶性，同时读出多组 Cauchy 线性式的乘积。第 5 节证明各位置可独立指定有限阶系数泛函，成本取决于总平方和及所需阶数。[检验](../../../../experiments/ec-dlog/research/test_cauchy_probes.log)包括不满足偶内积条件的三个反例和 36 组合并位置的多元展开。
- [按下标和赋权的精确覆盖](hankel-covers.md)将一类多元匹配的模二求和变成一次差值幂求和。可以按总进位数取系数，类别对齐与交换需要分别满足顶点覆盖条件。[小例](../../../../experiments/ec-dlog/research/test_hankel_covers.log)核对了 35 个带权系统。[带符号版本](signed-covers.md)还容许各边使用不同的正负号，以及未覆盖顶点按类给权。[固定检验](../../../../experiments/ec-dlog/research/test_signed_covers.log)核对了 9,198 个单类系数及 15 组匹配。
- [几何级数位置权和相对迹](scaled-covers.md)允许同一类别的不同表独立按下标乘几何级数，或逐类加入模 $s-1$ 的余数掩码。计费包含所用二元子域的大小 $s$。[检验](../../../../experiments/ec-dlog/research/test_scaled_covers.log)包括 27 张覆盖表、42 个局部多项式和 96 次中间配对。
- [中间长度的格方向](middle-lattice.md)将带线性相位的格高斯和费用分别按两段枚举和中段维数计费。[不等宽双线性高斯和](wide-phases.md)第 5、6 节给出任意指定 Hankel 矩阵经常数个参数改变后的全频率估计，包含选参成本。还缺少到有限整数盒的转换和原值重构。[小例](../../../../experiments/ec-dlog/research/test_wide_phases.log)覆盖两次 Poisson、复合模数、边界组合与子式向量。
- [本原频率与逐项误差](primitive-frequencies.md)给出一个窗口转换的限制。若全部本原复频率各自只保留少量外层输入，且逐项误差小于一，则经低次参数插值也不能恢复普遍非零的内层整数盒和。
- [特殊二次相位](structured-quadratic.md)给出可处理的小像群、低秩有理循环矩阵和有界子式模型。短下标行列式可消去一组换基幂底，尚未消去依赖输入的 Tate 单位。
- [公共指数插值与椭圆平移](incidence-ec.md)把迹筛选扩展到多个简单极点，检查固定低次坐标及低维表的转移条件。尚缺少一般椭圆倍数到乘法指数样本的构造。
- [商的 Laurent 支撑](quotient.md)、[壳权表与降层](shell-index.md)以及[局部解析窗口](global-windows.md)只给出各自模型中的限制，均不构成椭圆曲线离散对数的一般复杂度下界。

[矩阵同态的零点判据](new-support.md)利用双向扭点平移，对保留通用扭点判别性质的 Laurent 截断给出支撑下界。该下界不限制通过整体求和计算大支撑的可能性。

## 复核方式

在已配置原项目依赖的环境中，从根目录运行 `bash research/verify.sh`。可在末尾传入已编译的 Lake 依赖包父目录。脚本核验原稿的 145 条文件摘要，复核原验证记录与文稿的一致性，用 Python、mpmath 与 SageMath 重跑九十五份小例，再从源码编译原稿的 Rate、路线图的 ConstantFour、ConstantTargets 与三十八份新 Lean 文件，审计这四十一个模块的全部声明，最后检查十三份新稿的页数与文字层。脚本用临时目录，不替换原有日志。[本次记录](../../../../scripts/ec-dlog/research/verify.log)中四十一个模块合计 1,930 项声明，含 1,679 个定理条目。

十三份新稿可从项目根目录分别用 `python3 -B research/build_supplement.py`、`python3 -B research/build_modular.py`、`python3 -B research/build_graphs.py`、`python3 -B research/build_moments.py`、`python3 -B research/build_ordinary.py`、`python3 -B research/build_constants.py`、`python3 -B research/build_tables.py`、`python3 -B research/build_products.py`、`python3 -B research/build_pairings.py`、`python3 -B research/build_probes.py`、`python3 -B research/build_endo.py`、`python3 -B research/build_cones.py` 和 `python3 -B research/build_kernel.py` 重建。需有 XeLaTeX、Pandoc、Noto 中文字体、pypdf 和 ReportLab。

## 参考稿版本

| 文件 | 核对位置 | SHA-256 |
| --- | --- | --- |
| binary-logarithms.pdf | 公共乘法指数插值、四次曲线关系表 | 1aafb4c9ba2137989f264564f688073d3f0b26962fcb9e866ec8d657f64a148d |
| binary-elliptic-discrete-logarithms.pdf | 同时有理提升、两端设定、余类投影与多层插值 | 8227136e3bc027ad406a211b987f5bf47861453a88e1e11e207e2d46ed751c3e |

表内摘要对应第一阶段核对时的文件。二元乘法群稿后来有更新。新稿另记下了[实际参考的五个章节源码摘要](graph-sources.sha256)，此文件仅标记所用版本，不要求同级工作区停止更新。这些用户参考稿仅作只读核查。沿用的通用引理及来源见原研究稿及[文献表](../paper/bibliography.tex)。
