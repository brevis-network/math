# 特征二有限域离散对数的确定性多项式时间算法

**Kaiyi Zhang** · 预印本 v1.1 · 2026 年 12 月 14 日 · [English](README.md) · [英文证明导读](short-proof.md) · [引用信息](CITATION.cff) · [版本与附件](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.1)

**摘要**　我们给出一个在经典计算机上求解 $\mathbb{F}_{2^n}^{\times}$ 中离散对数的确定性多项式时间算法。给定幂基表示的域和非零元素 $g,h$，算法求出 $g$ 的精确阶 $e$，并返回满足 $g^x=h$ 的最小非负整数 $x$，或给出无解见证 $g^e=1\ne h^e$。计入全部预处理，算法需要 $\widetilde{O}(n^{14})$ 次位运算和 $\widetilde{O}(n^9)$ 个工作位。无需预先提供生成元、阶、建议串或因数分解。

我们在 Lean 4 中证明了正确性和多项式时间性，具体的位复杂度上界另行推导。去掉 $2^n-1$ 的小素数幂后，以剩余因子为模数，利用椭圆曲线的循环同源和椭圆四次曲线的平面截面建立线性方程组。通过加权关联矩阵证明，方程组可以确定所选一次因子之比的对数，它们只差一个共同的可逆倍数。两轮多项式插值给出带有同一倍数的 $g,h$ 的对数，在求解 $x$ 的线性同余式时，这个倍数可以消去。

**研究与核验范围**　作者提出研究目标，OpenAI Codex 深度参与算法设计、推导、形式化、编程、核验和写作。正文主要由 AI 生成。按作者声明，截至此版本，尚无任何部分同时经过人类核查并理解。文稿有待外部同行评审。

| 想核查的内容 | 入口 |
|---|---|
| 完整数学论证、位复杂度和算例 | [英文论文](paper.pdf) · [LaTeX](build/main.tex) |
| 用中文理解两次插值和圆方程的秩证明 | [中文导读](GUIDE.zh.md) |
| 审查 $9.6618$ 的计费、奇异网格和证据范围 | [中文推导](research/adaptive.md) · [时间证明](build/budget.tex) · [空间证明](build/projector.tex) · [有限检验](../../experiments/binary-dlog/tests/README.md) |
| 核查有固定数值指数的单带定理 | [中文说明](research/explicit_tm.md) · [公开命题](../../lean/binary-dlog/priced/SingleStatement.lean) · [重建和导出](../../lean/binary-dlog/priced/README.md) |
| 只用 Lean 基础库读逐位定义 | [101 行题目](../../lean/binary-dlog/bare/BitDLPStatement.lean) · [模型等价证明](../../lean/binary-dlog/bare/BitDLPEquivalence.lean) · [核验记录](../../lean/binary-dlog/bare/README.md) |
| 使用 Mathlib 多项式和图灵机定义 | [公开规格](../../lean/binary-dlog/formal/BinaryPT/PublicStatement.lean) · [证明入口](../../lean/binary-dlog/formal/BinaryPT/Solve.lean) |
| 任意抽象特征二有限域上的推论 | [命题与推导](../../lean/binary-dlog/checks/AbstractField.lean) · [应用](../../lean/binary-dlog/checks/AbstractApply.lean) |
| 未给出基或模多项式，仅允许加法、乘法和相等测试 | [转换和下界](../../lean/binary-dlog/oracle/README.md) · [Python](../../experiments/binary-dlog/reference/opaque.py) |
| 从源代码重建或直接核验导出的证明 | [独立核验](../../lean/binary-dlog/checks/README.md) · [压缩证明](../../lean/binary-dlog/output/proof/) · [形式化工程](../../lean/binary-dlog/formal/README.md) |
| 小例、矩阵规模与有限证书 | [Python 参考实现](../../experiments/binary-dlog/reference/README.md) · [实验说明](../../experiments/binary-dlog/tests/README.md) |

## 1　问题与结论

给定任意 $n\ge1$、首一不可约多项式 $f\in\mathbb F_2[T]$，以及
$F=\mathbb F_2[T]/(f)$ 中的非零元素 $g,h$。先算出 $e=\operatorname{ord}(g)$，再给出以下两种报告之一。

* 有解时，返回最小的 $0\le j<e$ 使 $g^j=h$。
* 无解时，同时保证 $g^e=1$ 和 $h^e\ne1$。这两次幂运算足以独立排除一切指数。

允许底数生成真子群，无需输入生成元、群阶的素因子分解、对数表或随机数。证明不使用 GRH。域的乘法群是问题本身。椭圆曲线只用于一个大小为 $O(n^2)$ 的辅助域上的构造。

**Lean 命题**中，一张有限状态、有限字母表的确定性单带转移表和一个自然数 $k$ 先于一切输入固定。任意二进制串 $w$ 都在 $(|w|+2)^k$ 步内停机。合法输入为 $f,g,h$ 各自从常数项开始的系数串，长度依次为 $n+1,n,n$。非法输入恰好返回拒绝码。有效输出直接用 $\mathbb F_2[T]$ 中的整除关系定义，包含阶和最小性。另有推论把它等价地解释为任意特征二有限域中以同一幂基输入的幂等式。计时从输入位串已在带上开始。

**未提供坐标时**，令 $d=[\mathbb F_2(g):\mathbb F_2]$。加法、乘法及相等测试共用至多 $3d^2+17d$ 次，即可转到一次 $d$ 次幂基求解。若目标不在该子域，则以 $1$ 为临时目标求底数的阶，再返回无解。这个转换和查询数上界见 [Lean 推论](../../lean/binary-dlog/oracle/BlackReduction.lean)。实际位成本还取决于外部域运算的实现。

## 2　为什么有可能

设 $M=2^n-1$。切掉小素数幂后，剩下的合数 $L$ 可以整体处理。用辅助扩域中的一组一次因子比值 $B_z$，构造一张模 $L$ 的表 $b_z$。需要的只是所有对数共用同一个可逆比例。对每个输入 $w$ 做已知幂运算，就会得到形如

$$
     w^{(M/L)b_z}=\lambda(1+\beta z)^X
$$

的样本，$\lambda$ 可以未知。取样点只覆盖小域中的一个迹条件子集。第一轮线性插值估计 $X$ 的每个数位，平移后第二轮插值精确读出整个 $X$。底数和目标用同一张表，公共比例在线性同余中抵消。

制表使用椭圆曲线四次嵌入的平面截面。整数关联矩阵满足一个交叉内积恒等式。在模 $L^2$ 下比较两个可能的解，误差的乘积消失，而关键自内积正好是 $L$ 乘单位。因而所有可用坐标的二阶子式在模 $L$ 下都为零。再用插值的生成性，证明所需投影恰为自由秩一。这一步不需要整张矩阵只有一维核，也不用假设随机关系足够独立。

## 3　时间、空间和实际规模

下表给出论文中可独立阅读的多带机位运算上界。符号 $\widetilde O$ 隐去对数幂。除最后的后续查询外，各项包括全部准备成本。

| 方法 | 位时间 | 工作位 |
|---|---:|---:|
| 基本确定性算法 | $\widetilde O(n^{14})$ | $\widetilde O(n^9)$ |
| 节省空间的确定性算法 | $\widetilde O(n^{14})$ | $\widetilde O(n^4)$ |
| [节省空间，使用混合平面乘法](build/mixed.tex) | $n^{66/5+o(1)}$ | $\widetilde O(n^4)$ |
| [先求平移方阵的核](build/fast.tex) | $n^{10+o(1)}$ | $\widetilde O(n^9)$ |
| [自适应选行与分批求核](research/adaptive.md) | $n^{9.6618+o(1)}$ | $\widetilde O(n^{8.486})$ |
| Las Vegas 算法，直接随机分桶 | 期望 $n^{9+o(1)}$ | $\widetilde O(n^8)$ |
| [Las Vegas 算法，沿仿射直线求带符号和](build/folding.tex) | 期望 $n^{8+o(1)}$ | $n^{4+o(1)}$ |
| 同一次数的后续查询 | $n^{13/4+o(1)}$ | $\widetilde O(n^3)$ |

最后一行允许使用仅依赖 $n$ 的 $O(n^2)$ 位表，可以更换不可约多项式。该表可确定性制备，也可以在期望 $n^{8+o(1)}$ 位时间内制备。随附生成元后可在 $\widetilde O(n^3)$ 位时间核验。

自适应算法的极限指数为 $9.6617636348033374\ldots$，使用固定有理比例即可得到 $9.6618$。快速确定性算法和在线查询使用论文引用的[矩形矩阵乘法上界](https://arxiv.org/pdf/2610.30054#page=2)。基本算法、带符号求和方法和 Lean 主定理均独立于这一文献结果。[补充 Lean 模块](../../lean/binary-dlog/extra/README.md)验证了带符号求和的秩损失、三网格判据、移位逆矩阵换基、试点秩损失、奇异网格配对和固定比例的指数算术等步骤。[按列分批](build/budget.tex)可将工作位上界从 $\widetilde O(n^9)$ 降至 $\widetilde O(n^{8.975})$。进一步用[双侧折叠求值](build/condense.tex)提取像基，配合分组计算多项式矩阵，可达 $\widetilde O(n^{8.5})$ 工作位。[两次压缩后只展开核基](build/projector.tex)把上界进一步降到 $\widetilde O(n^{8.486})$。这里的复杂度对应给定数学算法及计算模型，无法直接推断 Lean、Python 或 C++ 可执行程序的耗时。

**实际规模很大。** 标准参数第一次需要非平凡制表分支是在 $n=31$。此时 $q=4\,194\,304$，Lean 布局有 17,592,192,335,695 列和 73,784,953,192,472,102,792 行。形式证明不依赖实际列出这张矩阵。较大次数的数值实验使用另行证明或逐项核验的缩小参数。

## 4　几分钟内能核查的部分

从本目录执行以下命令，使用 Python 3 标准库。请保持断言开启。

```bash
python3 -BS -m reference solve 0x13 2 11
python3 -BS -m reference solve 0x13 8 2
python3 -BS -m reference size 31
python3 -BS tests/check_published.py
python3 -BS formal/verify-logs.py
python3 -BS tests/check_budget.py
python3 -BS tests/check_blocks.py
```

第一例在 $T^4+T+1$ 下返回阶 15、指数 7。第二例底数为 $T^3$，阶 5，目标 $T$ 的五次幂编码为 6，故无解。第三条只计算维数。第四条独立核对十个次数上的 17 组结果，包括不可约性、素性证书、精确阶和最小解或无解。第五条复核源码摘要及已保存的审计记录。最后两条分别核对快速算法的指数算术和分块求解。还可用 `python3 -BS checks/replay_adaptive.py` 一次重算自适应算法的 11 个标准库测试并与归档日志比较。重新做证明类型检查见下节。

例如在 $T^{256}+T^{10}+T^5+T^2+1$ 定义的域中，$T$ 的阶为 $2^{256}-1$，$\log_T(T+1)$ 为

```text
22928580326165511958494515843249267194111962539778797914076675796261938307298
```

该固定算例在辅助域 $q=256$ 上使用配对样本和子域范数。保存的核向量可用于跳过消元，也可从头重算。对十个给定元素的全部 100 个有序对，49 对有解、51 对无解。[实验记录](../../experiments/binary-dlog/tests/binary256.json)和[配对证明](build/paired.tex)区分了单例复核、给定参数的全指数恢复和一般次数的统一证明。

## 5　重新检查证明

已安装匹配的 Lean 工具链和依赖时，以下命令重建主结论并核查输入语义。

```bash
cd formal
lake build BinaryPT.Solve
lake env bash ../checks/check.sh
lake env bash ../checks/abstract.sh
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose BinaryPT.Solve
```

[从文本导出核验](../../lean/binary-dlog/checks/README.md)提供另一条路径。独立命题的 26,989,268 字节是完整证明导出的精确前缀。主定理只使用 `propext`、`Classical.choice`、`Quot.sound`，依赖中没有 `unsafe` 或 `partial`。从无项目和依赖编译缓存的目录重建时，完整导出有三个字节不同，均为绑定变量的显示名后缀。[逐记录比较](../../lean/binary-dlog/checks/logs/compare-builds.log)及[重建后的六种检查配置](../../lean/binary-dlog/checks/logs/clean-external.log)均已保存。检查工具有部分共同的实现基础，版本兼容情况详见核验说明。

另有[只用布尔列表、逐位乘法和整数纸带的版本](../../lean/binary-dlog/bare/README.md)。独立导出的逐位命题共 1,222,419 字节，是 697,241,833 字节完整证明的精确前缀。逐位版和 Mathlib 版逐步等价，共用同一个求解算法。逐位版的[首次导出](../../lean/binary-dlog/bare/logs/external.log)和[重建导出](../../lean/binary-dlog/bare/logs/clean-external.log)也都通过这六种检查配置。

[定量单带版](../../lean/binary-dlog/priced/README.md)保持原公开输入输出约定，将指数明确写进命题。其 26,989,673 字节独立命题是 725,330,835 字节证明的精确前缀。可直接核查 [Lean 审计](../../lean/binary-dlog/priced/logs/Audit.log)、[两次导出比较](../../lean/binary-dlog/priced/logs/compare.log)和 [Nanoda 记录](../../lean/binary-dlog/priced/logs/nanoda.log)。核验给定的导出无需重跑生成器。

发布包按需选择一种即可。`binary-logarithms-source.zip` 包含主文、源码和核验记录。`-complete.zip` 增加 Mathlib 版证明，`-bits.zip` 增加逐位版证明，`-single.zip` 增加定量单带版证明。每个包均有内部 `SHA256SUMS`。核对下载文件和包内成员见[发布包检查](../../lean/binary-dlog/checks/README.md)。

## 6　与相关工作及本版本的关系

参考的 [Zhang 预印本](https://hexagonmath.org/2612.01628v1)处理任意有限域，给出 $L_Q[1/2,2\sqrt6]$ 的确定性时间上界。本工作专注于特征二，利用 Frobenius 平方运算与迹投影。两者的适用范围和推导不同。论文还列出 [Kleinjung 与 Wesolowski](https://arxiv.org/abs/1906.10668)、[Lido](https://arxiv.org/abs/2206.10327v2) 的椭圆表示工作及其他相关文献。这里不主张已经确立文献优先权。

本篇是独立的新稿，沿用仓库中论文与代码分别授权的方式。论文、TeX 源码和数学导读使用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)，代码与 Lean 工程使用 [MIT](../../lean/binary-dlog/LICENSE)。验证命令默认在解压发布包的 `binary-logarithms/` 目录中运行。若直接克隆 GitHub 仓库，见[仓库复核命令](README.md#reproduce-the-checks)。
