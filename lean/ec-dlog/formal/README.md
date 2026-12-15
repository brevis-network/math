# Lean 证明怎样阅读

[汇总导入](ECIdentity.lean) 按主题载入各模块。[严格编译脚本](check.sh) 使用 `lean -DwarningAsError=true` 独立编译并审查指定声明。随后 [Audit.lean](Audit.lean) 遍历导入的每个项目模块的所有内核声明，检查这些声明依赖的公理，涵盖私有辅助引理及自动生成的声明。审计要求所有源模块都已导入，且不允许项目另声明公理。允许的公共依赖是 `propext`、`Classical.choice` 和 `Quot.sound`。

**阅读时先看定理的输入假设。** 例如 `Rate.polynomial_l_bound` 要求具体时间受分项模型控制。公理审计通过只说明从这些前提到结论的推导没有额外公理。实际算法是否给出那一费用，仍须核对附录 G。

## 从奇数分量的总归约往回读

建议先读 [RationalPrefix](ECIdentity/RationalPrefix.lean) 的 `odd_component`。它把定阶和求解所需的两个前缀系统、相位表的精度和解的判定放在同一定理中。给定 `Setup`、`Setup.Columns`、`RationalData` 和所列大小条件，每个前缀都能拆为至多 $2d^2$ 片。展开 `Prefixes`、`Piece` 和 `Decodes` 可以核对每个辅助素数上的相位数。定理保证存在一组满足精度条件的二进有理数，任何达到该精度的回答都重构出同一个原域值。

这里额外要读的 `RationalData` 只含有理系数幂级数上的普通网值比较与奇倍乘法则。对选定的一组结点及纵坐标分支，这两条等式可传到全部合格的辅助素数。证明使用共同系数环 $\mathbb Z[1/(H_0!)]$。正文中 $H_0=3+\lambda_s^2$，形式证明为统一处理无序的结点集合，用所有种子的公共上界代替 $\lambda_s$。实际运算不求阶乘，也不计算有理系数的无限级数。

总归约可拆为下列三步。

1. [MainReduction](ECIdentity/MainReduction.lean) 中的 `odd_component` 对定阶和给定目标分别使用一组网数据。由 `Setup` 和 `Setup.Columns` 等条件，它给出两套前缀的 `Covers`、搜索轨迹的存在唯一性、最小解或无解判定。将定阶时减掉的起点前缀只查询一次，总共至多 $3\lceil\log_2 M\rceil+3$ 次前缀查询。此处 $M$ 是与特征互素的奇消去数，且已排除小阶情形。
2. [SeededModel](ECIdentity/SeededModel.lean) 的 `from_covers` 可分别接收这两个 `Covers`。它为所有前缀选同一组有界素数作为结点参数，每个前缀拆至多 $2d^2$ 个片段。每片给出有界的辅助素数集合，排除原特征。展开 `fragment` 和 `Reads` 可以看到，若各分支的 `GeometricAt` 成立，就存在可用的二次相位表，并且任一满足精度的回答都重构出该片的确切域值。`available_replies` 证明二进有理近似存在，未给出计算费用。
3. [BaseReduction](ECIdentity/BaseReduction.lean) 的 `geometric` 由有理系数上的两条等式推出每一个所需的 `GeometricAt`。证明只在有理系数上使用任意多结点参数的乘性独立性。`quotient_transfer` 在约化前先确定正则商，即使约化后分母整条级数消失仍可使用。`ordinary_of_shift` 另给出通过极化、带偏移的 Ward 关系和倍点公式验证普通网值的充分条件。`from_generic` 可由通用网的几何条件推出奇倍乘法则。

这些结论把前缀的数学定义、单项几何公式与求和恢复分开，方便反向检查有无把待求和的值预设为前提。先读 `Setup.generic`、`Setup.locus` 和 `Setup.Columns`，再读 `RationalData` 及 `Table.accurate`。它们是连接手写部分的主要条件。

## 从问题到整数盒

| 位置 | 适合先读的声明 | 输入及验证内容 |
| --- | --- | --- |
| [JetHeight](ECIdentity/JetHeight.lean) | `reducedIntegralNet`、`height_and_specialization` | 给定合流行列式等式，推导局部参数、清分母和多线性代表的次数与系数界 |
| [JetSpecialize](ECIdentity/JetSpecialize.lean) | `coordinate_domain`、`signed_height`、`evaluate_signedValue` | 验证通用整环、局部化单射、自由基及合流式的完整有符号专门化。以该合流式为网值定义 |
| [Telescope](ECIdentity/Telescope.lean) | `regular_identity`、`specialized_identity` | 从 Ward 关系及通用非零值证明带权公式，约消在专门化之前发生 |
| [Division](ECIdentity/Division.lean) | `Generic.odd_support` | 使用 mathlib 除法多项式和齐次形式，验证奇倍乘在关系点的取值 |
| [DivisionHeight](ECIdentity/DivisionHeight.lean) | `preΨ_homogeneous`、`no_point_vars`、`sum_mass_sharp` | 给出通用除法多项式的权次、变量范围和整数系数绝对值之和的界 |
| [JetQuotient](ECIdentity/JetQuotient.lean) | `specialize_quotient`、`quotient_lift`、`mixed_product` | 用有符号合流式和实际除法多项式控制商的清分母、零下标及整项乘积的次数和范数 |
| [Orbit](ECIdentity/Orbit.lean) | `Generators.locus`、`Generators.witness` | 在给定通用网、生成元与仿射极化等几何数据时，推出特化零点关系和支撑 |
| [Witness](ECIdentity/Witness.lean) | `mass_ne_zero`、`membership` | 从 `Data` 所列条件推出零点探测，覆盖整数向量零 |
| [Support](ECIdentity/Support.lean) | `first_doubling`、`full_period_iff` | 定阶时的第一次命中和一周期内的无相消判断 |
| [Search](ECIdentity/Search.lean) | `two_net_trajectory`、`mixed_components` | 验证倍增及二分的数学轨迹和查询数。验证素数幂逐位条件、互素分量的周期与合并 |
| [Digits](ECIdentity/Digits.lean) | `digit_system`、`prefix_affine` | 将带权前缀写成整数盒上的仿射下标和。验证进制卷积、合法偏移及范数界 |
| [Pullback](ECIdentity/Pullback.lean) | `normalized_pullback`、`normalized_quotient`、`canonical_prefix` | 给定通用网定律、商恒等式和特化的支撑条件，验证列尺度、可去商的变基及仿射前缀的二次指数和总界 |
| [Edge](ECIdentity/Edge.lean) | `listed_original`、`prefix_interface`、`Branch.fromProducts` | 逐个列出奇增量对应的网值、商与外部权，保留重复因子，检验前缀和盒数 |
| [Radix](ECIdentity/Radix.lean) | `Stage.limit_sum`、`Stage.CertifiedFragment`、`all_prefixes` | 从实际数字卷积导出各片的统一输入界，将列变换后的前缀与各片恢复公式相接 |

## 从形式级数到标量

| 位置 | 适合先读的声明 | 输入及验证内容 |
| --- | --- | --- |
| [Scales](ECIdentity/Scales.lean) | `sigma_theta`、`regular_at_relation` | 核对二次指数消去、尺度因子、倍乘商和极化所需的幂次 |
| [TateChange](ECIdentity/TateChange.lean) | `forward_bijective`、`equation_iff` | 长方程坐标变换、节点初值、可逆导数及五参数的逐阶提升 |
| [TateParameter](ECIdentity/TateParameter.lean) | `tail_gain`、`exists_unique_family`、`inverse_parameter` | 验证 Tate 横坐标实际尾项的阶数增益、乘法参数的存在唯一性与逆参数 |
| [ParameterTransport](ECIdentity/ParameterTransport.lean) | `parameters_map`、`normalizeX_map` | 证明五个变换参数、尺度和归一化横坐标与系数环同态相容 |
| [SeriesTransport](ECIdentity/SeriesTransport.lean) | `map_X`、`net_map`、`regular_map` | 证明 Tate 横坐标方程、theta 网值和正则商与系数环同态相容，允许非单射 |
| [Boxes](ECIdentity/Boxes.lean) | `jacobi_product`、`fourBoxes_normalization` | 在幂零截断下验证 Jacobi 乘积、几何和配对、四盒恒等式和可去值 |
| [Joint](ECIdentity/Joint.lean) | `flat_quadratic`、`counts_for_digit_edge`、`shift_product` | 从 Tate 右端的有限乘积得到整数盒联合和、二次多项式见证、维数及移位 |
| [Duplication](ECIdentity/Duplication.lean) | `theta_square`、`fourBoxes_fine` | 平方拆分及短矩形截断 |
| [NodalDet](ECIdentity/NodalDet.lean) | `det_nodal`、`prime_residue_test` | 结点处的幺三角换列、Vandermonde 行列式及素数常数项的乘性独立 |
| [NodalPrimes](ECIdentity/NodalPrimes.lean) | `available`、`Seeds.independent`、`Seeds.good`、`Seeds.pair` | 选取有界素数，特征零中验证乘性独立，在辅助特征下只用一元及二元单位条件 |
| [IntegralBase](ECIdentity/IntegralBase.lean) | `small_unit`、`series_injective`、`transfer` | 将共同系数环嵌入有理数并约化到任意足够大的素域，使有理级数上的等式可逐系数传递 |
| [CentreUnits](ECIdentity/CentreUnits.lean) | `derivative`、`separated`、`node_pair` | 同时控制两种初值、导数、横坐标差与成对参数的单位条件 |
| [IntegralFibre](ECIdentity/IntegralFibre.lean) | `specialize_map`、`map_primeSplit`、`map_frame` | 构造共同系数环上的纵坐标根和开集上的求值同态，证明其约化与先约化再求值一致 |
| [SplitFibre](ECIdentity/SplitFibre.lean) | `primeSplit`、`frame_atPoints`、`finite_labels` | 构造整数提升后的两个纵坐标分支，证明求值与截断相容以及分支穷尽且唯一 |
| [Uniqueness](ECIdentity/Uniqueness.lean) | `rank_three_obstruction`、`equal_series` | 刻画奇偶类符号歧义，证明用零一向量初值或偏移恒等式可以排除它 |
| [TateAddition](ECIdentity/TateAddition.lean) | `series_full`、`series_polarized`、`series_comparison` | 从有限恒等式到形式幂级数的 Ward 与极化公式。比较定理还须给出独立候选的几何恒等式 |
| [TateModel](ECIdentity/TateModel.lean) | `Geometry.of_generic`、`Geometry.of_bounded_mul`、`at_precision` | 从逐因子的几何恒等式构造有限模型。普通网值公式和非关系处的乘法律足以导出商，真实关系处只用相邻网值 |
| [Branches](ECIdentity/Branches.lean) | `interpolate_then_truncate`、`branches_to_polynomial` | 多线性分支权、普通代表次数、插值与截断的顺序 |
| [Implicit](ECIdentity/Implicit.lean) | `finite_lagrange`、`branch_formula` | 大辅助特征下的有限 Lagrange 系数公式 |
| [ResidueKernel](ECIdentity/ResidueKernel.lean) | `smallres_twice`、`branch_residue` | 任意交换环与参数理想下的有限留数、简单根和幂和折半 |
| [Projection](ECIdentity/Projection.lean) | `truncated_projection`、`finite_field_ratio` | 高阶公比存在、几何节点和截断插值权递推 |
| [ShortCRT](ECIdentity/ShortCRT.lean) | `allcoeff_lattice`、`recover_target` | 短乘子的局部消去、所有坐标、显式进位及目标域还原。乘子长度和存在性用外部估计 |

## 从单项恒等式到原域片段

| 位置 | 适合先读的声明 | 输入及验证内容 |
| --- | --- | --- |
| [Flatten](ECIdentity/Flatten.lean) | `joint_plan`、`series_recovery` | 固定整值二次式的共同表示，选普通多项式代表、移位、插值后截断，恢复联合求和的级数 |
| [ExplicitPowers](ECIdentity/ExplicitPowers.lean) | `E`、`explicit_family`、`Fits.recover_sum` | 写出每个符号、参数及外部底数的实际指数，并验证联合展开 |
| [PowerBudget](ECIdentity/PowerBudget.lean) | `ordinaryE_sharp`、`quotientE_sharp`、`quotientT_sharp` | 验证单个网值和倍乘商对单位及退化参数的指数界 |
| [ExactNode](ECIdentity/ExactNode.lean) | `of_plan`、`observation_fraction`、`series_polynomial` | 各插值点上选择生成元和有界幂指数，建立频率精度与精确舍入、整值二次式和普通代表的联系 |
| [Reassembly](ECIdentity/Reassembly.lean) | `numerator_height`、`join_eq`、`exact_lifted` | 从整数多线性代表的次数和范数界、分支数据及带符号 CRT 重构原域值 |
| [MixedRecovery](ECIdentity/MixedRecovery.lean) | `Mixed.representative_exists`、`Mixed.exact_mixed` | 对实际的网值和商的乘积构造代表并给出统一的截断阶与位长 |
| [Synthesis](ECIdentity/Synthesis.lean) | `Model`、`RecoveryOf`、`exact_box` | 给出分支上的逐因子模型时，选择有限相位表并从满足绝对误差的回答重构原域加权和 |
| [PrimeSupply](ECIdentity/PrimeSupply.lean) | `enough`、`supply` | 由中心二项式系数给出含阈值、排除集和所需个数的显式试除上界 |
| [Uniform](ECIdentity/Uniform.lean) | `explicit`、`exact_auxiliary`、`phase_count` | 在选素数前给出普通多项式总指数界，核对每个辅助素数下所需的节点和频率数 |

## 数值论证及附录中的改进

| 位置 | 适合先读的声明 | 输入及验证内容 |
| --- | --- | --- |
| [Fourier](ECIdentity/Fourier.lean) | `selector₂`、`recover_prime` | 字符反演、指定系数提取及精确舍入 |
| [Gram](ECIdentity/Gram.lean) | `one_child_bound`、`error_with_pivot` | 从近似对角及一列恢复整组复数，控制选中分支的递归精度 |
| [Poisson](ECIdentity/Poisson.lean) | `poisson_one`、`poisson_two`、`manuscript_radius` | 两次求和的收敛性、对偶格、平移相位与正交分解。给定合法基、连续块界和切点时，从输入尺度推出体积、放大因子与有限截断误差 |
| [LatticeBudget](ECIdentity/LatticeBudget.lean) | `Cuts.shifted_precision`、`coarse_precision` | 从 HKZ 连续块不等式推导分段乘积，控制枚举节点及无限高斯尾。实际有理基变换另由手写证明 |
| [Doubling](ECIdentity/Doubling.lean) | `table_double`、`recovered_sum` | 在给定精确最近点表及局部舍入误差时，证明归一化无限和倍增与各层误差界 |
| [Window](ECIdentity/Window.lean) | `infinite_expansion`、`approximation` | 已给出反射和质量界时的径向反演、混叠及误差估计 |
| [Balanced](ECIdentity/Balanced.lean) 与 [Shell](ECIdentity/Shell.lean) | `normSq_gap`、`Path.uniform_bound` | 平衡数位的唯一最小表示及未知阶的壳查询 |
| [Cone](ECIdentity/Cone.lean) 与 [Sector](ECIdentity/Sector.lean) | `clipped_cone`、`sector_cone` | 锥反射、斜率分界和符号 |
| [Residue](ECIdentity/Residue.lean) | `constant_weights`、`product_compression` | 把截断计数矩阵的相容性作为前提，验证共同权重与多层求和。模形式部分见附录 E |
| [Oriented](ECIdentity/Oriented.lean) | `oriented_series`、`full_coefficient` | 新有向锥与旧展开的逐阶系数等式、支持及分段 |
| [CarryHash](ECIdentity/CarryHash.lean) | `exists_separating`、`covered_recovery`、`grid_least` | 进位分离、命中数位提取及交错刻度下的最小见证 |
| [Cyclotomic](ECIdentity/Cyclotomic.lean) | `unit_product_explicit`、`signed_schedule` | 逐位提升、分圆单位积和带符号增量的长度及端点界 |
| [Rate](ECIdentity/Rate.lean) | `composed_rate`、`shared_l_bound`、`polynomial_l_bound` | 从分项成本模型推出总界，包含取整、自然对数换底及主常数的代数最优化 |

## 仍需手写证明的部分

- 光滑曲线上的主除子判据、通用网的几何构造与群律、合流行列式与 theta 网值的完整比较仍须在主稿第 2 至 4 节核对。形式参数的构造已经证明，初始纵坐标符号的一致性本身不能代替完整比较。
- 第 6 节的实际点计数和特征扭点微分算法需要其几何证明。抽象查询轨迹不提供这些运算的实现。
- 审核附录 E 的快速版本时，须核对层与特征互素、同余定理和另一尖点的整性。主定理的量级和附录 G 都不依赖这一引理。
- 数学存在定理到有理位运算程序、时间与存储的完整衔接仍依赖正文。素数的数量和数值上界已有形式证明，顺序扫描成本、LLL 与 HKZ 约化过程、求积和重算层数仍要单独检查。

编译步骤及所用版本见[项目说明](../../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/README.md)，本次检查输出见[形式验证记录](../../../experiments/ec-dlog/verification/lean.log)。
