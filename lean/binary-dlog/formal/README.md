# 特征 2 离散对数的 Lean 形式化

**公开定理是 [BinaryDLP.polynomial_time](BinaryPT/Solve.lean)。** 它的完整类型是 [BinaryDLP.PolynomialTime](BinaryPT/PublicStatement.lean)。读者可先单独检查这个只导入 Mathlib 的命题文件。它用二元多项式整除、二进制串和确定性单带图灵机描述问题，不引用算法中的任何定义。

可执行入口是 [BinarySecant.run](BinarySecant/Universal.lean)。给定二元不可约多项式和两个非零剩余类 $x,y$，程序计算 $x$ 的乘法阶，并求解 $x^j=y$。底数可以生成真子群。程序从输入构造所需的辅助域、曲线与矩阵，不需要对数表、生成元或大素因子分解作为输入。

**[BinaryCM.discrete_logarithm](BinaryCM/Main.lean) 证明了对每个合法输入，程序都会返回正确的报告。** 该定理的前提只有定义多项式的次数、长度、首一性与不可约性，以及两个输入向量的长度与非零性。椭圆曲线的存在性已在 Lean 中证明，证明不使用 GRH。

**[BinaryPT.discrete_logarithm](BinaryPT/Main.lean) 给出确定性单带图灵机上的统一多项式时间定理。** 存在一张固定的有限转移表和一个固定的自然数 $k$，对每个次数 $n$ 及每个合法输入，从 $3n+1$ 个系数位出发，在 $(n+2)^k$ 步内停机并写出上述报告。步数指 Mathlib 的 `Turing.TM0.step`。该定理没有给出实用的指数 $k$，也没有给 Lean 编译器生成的代码计时。

## 试运行

代码使用 Lean 4.33.1。项目在 `lean-toolchain` 和 `lake-manifest.json` 中指定工具链与依赖版本。安装 Elan 和 Git 后在本目录执行以下命令。

```bash
lake exe cache get
lake build
lake env lean ExamplesSecant.lean
```

首次构建需要下载 Mathlib 及其依赖。已配置相应工具链和本地依赖缓存时可以直接构建。

### 命令行

[Run.lean](Run.lean) 把命令行的四个参数转交给 `BinarySecant.run`。第一个参数是域次数，之后三个位串依次为定义多项式、底数和目标。**位串最左边是常数项**，例如 `0100` 表示 $X$，`0001` 表示 $X^3$。

| 在本目录运行 | 预期结果 |
|---|---|
| `lake env lean --run Run.lean 4 11001 0100 1101` | 周期 15，最小指数 7 |
| `lake env lean --run Run.lean 4 11001 0001 0100` | 周期 5，无解 |
| `lake env lean --run Run.lean 8 101110001 01000000 10000010` | 周期 255，最小指数 191 |
| `lake env lean --run Run.lean 4 11001 0100 1101 15 7` | 直接检查周期幂和候选指数 |
| `lake env lean --run Run.lean 4 11001 0001 0100 5 none` | 直接检查无解证书 |
| `lake env lean --run Run.lean 4 11001 0100 1101 15 none` | 拒绝错误的无解证书 |

末尾加上周期和答案时只调用检查器。命令成功返回状态码 0，程序或检查器拒绝时返回 1，参数格式错误时返回 2。命令行解析和打印属于薄包装，形式化的正确性定理针对接收到系数列表的 `BinarySecant.run`。

### 在 Lean 中调用

下例可保存为本目录中的 Lean 文件，用 `lake env lean` 执行。

```lean
import BinaryPT

#eval (BinarySecant.run 4 [1,1,0,0,1] [0,1,0,0] [1,1,0,1]).map
  (fun r => (r.period, r.answer))
#eval (BinarySecant.run 4 [1,1,0,0,1] [0,0,0,1] [0,1,0,0]).map
  (fun r => (r.period, r.answer))

#check BinaryDLP.polynomial_time
#print axioms BinaryDLP.polynomial_time
#check BinaryCM.discrete_logarithm
#check BinaryCM.run_domain
#check BinaryCM.run_correct
#check BinaryPT.discrete_logarithm
#check BinaryPT.total
#check BinaryPT.alphabet
```

四个输入依次为域次数 $n$、定义多项式和两个域元素的系数列表。列表按幂次从低到高排列，长度分别为 $n+1,n,n$。元素的类型是 `ZMod 2`，各向量用 0 和 1 表示。完整的输入谓词是 [BinaryCircle.BinaryInput.WellFormed](BinaryCircle/BinaryInput.lean)。

* 第一例在 $\mathbf F_2[X]/(X^4+X+1)$ 中求 $X^j=1+X+X^3$，输出 `some (15, some 7)`。
* 第二例取底数 $X^3$，目标为 $X$，输出 `some (5, none)`。底数的五次幂为 1，而目标的五次幂不为 1。
* 外层 `none` 恰好表示输入不合法，例如定义多项式可约、任一个输入域元素为零或长度不合法。

[ExamplesSecant.lean](ExamplesSecant.lean) 还单独测试了合数模数上的投影消元。该合成矩阵测试与上述两个真实小域测试分别覆盖不同计算步骤。

[ExamplesPublic.lean](ExamplesPublic.lean) 另有 8、16、20、40 次二元域的六组原始输入，包含两组无解。运行 `lake env lean ExamplesPublic.lean` 会逐例计算并核对阶、答案以及独立验证结果。这里用整数第 $i$ 位编码 $X^i$ 的系数。40 次例采用 $X^{40}+X^5+X^4+X^3+1$，底数为 $X$，目标的系数按位打包为 309594906617，周期为 $2^{40}-1$，最小指数为 507。该例走标准的小素数幂分支。

## 可验证的数学结论

[BinaryHermite.Report.Valid](BinaryHermite/Period.lean) 要求 `period = orderOf x`。若 `answer = some j`，则 $x^j=y$ 且 $j$ 最小。若 `answer = none`，则不存在非负整数解，并且 $x^{\rm period}=1\ne y^{\rm period}$。独立检查器 `BinaryCircle.BinaryInput.check` 验证幂等式和范围。对外部传入的报告，仅用这两个幂就能排除无解情形中的一切指数。对正例，检查器本身只验证一个解，程序正确性定理另行证明阶和解的最小性。

| 要核查的结论 | Lean 声明 |
|---|---|
| 独立命题，纸带字母、状态、输入与输出都有明确编号或位串编码 | `BinaryDLP.polynomial_time` |
| 原始求解结果符合二元多项式的整除与最小性条件 | `BinaryDLP.arithmetic_correct` |
| 单带机的字母与状态重编号，保留每次转移和停机 | `BinaryDLP.transport` |
| 确定性单带机的统一步数上界、实际报告和商域中的解 | `BinaryPT.discrete_logarithm` |
| 所有二进制输入串上都在多项式步内停机，拒绝恰好对应非法输入 | `BinaryPT.total` |
| 固定转移表、固定多项式和有限字母表，输入输出各用两个不同的非空白符号 | `BinaryPT.one_tape`、`BinaryPT.alphabet` |
| 多项式商域上的正确性定理，直接展开所有输入条件、阶和两种答案 | `BinaryCM.discrete_logarithm` |
| 返回报告当且仅当输入合法 | `BinaryCM.run_domain` |
| 对每个合法输入给出报告并证明独立检查通过 | `BinaryCM.run_correct` |
| 所有次数上都满足曲线分支所需的有限存在性条件 | `BinaryCM.ready` |
| 任何返回的报告都在相应的 `AdjoinRoot` 商域中有效，输入合法且独立检查通过 | `BinarySecant.run_sound` |
| 返回报告当且仅当输入合法并满足 `Ready n` | `BinarySecant.run_iff` |
| 在 `Ready n` 下，对所有合法输入都返回经验证的报告 | `BinarySecant.run_complete` |
| 用循环迹存在定理得到同一结论 | `BinarySecant.run_of_traces` |
| 有类型域输入的精确返回判据 | `BinarySecant.solve_iff` |
| 对标准参数的 $n<31$ 及 $n=40$，合法输入的成功性无需几何假设 | `BinarySecant.DirectDegrees.run_iff` |

### 曲线存在性的证明

次数 $n<4$ 时直接枚举。对于 $n\ge4$，令

$$
d=2n,\qquad s=2^{\lceil\log_2(32d)\rceil},\qquad q=s^2.
$$

从 $2^n-1$ 中剥除素因子不超过 $2q$ 的所有素数幂，余数记为 $L$。若 $L=1$，程序直接处理小素数幂。只有 $L>1$ 才进入曲线分支。

令 $k$ 是程序构造的 $q$ 元域，$m=4d(\lfloor q/(4d)\rfloor+1)$。`Ready n` 在需要曲线时仅要求 $k$ 上存在一条普通曲线，点数为 $m$，含有一个阶恰为 $d$ 的点。普通方程写成 $y^2+xy=x^3+Ax^2+c^2$，其中 $c\ne0$。这个条件与正在求解的 $x,y$ 无关，程序通过有限枚举寻找曲线与点。

[Existence.lean](BinarySecant/Existence.lean) 的 `PointAt k d m` 接受一般 Weierstrass 方程。定理 `Ready.of_cm` 把这一单个点的存在性接到主程序。`Parameters.trace_bounds` 证明 $t=q+1-m$ 为负奇数且 $t^2<q$。循环群生成元给出所需的 $d$ 阶点。[BinaryCM.point_at_above](BinaryCM/Realize.lean) 直接证明，对于任意特征 2 的有限域以及满足 $q<m$、$t$ 为奇数且 $t^2<q$ 的阶 $m$，存在有 $m$ 个有理点的椭圆曲线和一个阶为 $m$ 的有理点。`BinaryCM.ready` 通过 `Ready.of_above` 应用此定理。这个范围覆盖算法所选的全部阶，无需引入更宽的 `CyclicTraces` 假设。

证明使用 [复格及其二次同源链](BinaryCM/Lattice.lean) 与 [复乘的有理函数表示](BinaryCM/Analytic.lean)，在 [特征 2 处约化](BinaryCM/Reduction.lean) 后，将所得循环群的生成元和曲线系数 [下降到指定有限域](BinaryCM/Descend.lean)。复数、赋值和几何闭包只出现在存在性证明里。求解程序仍以小域上的枚举和有限域算术构造曲线。

### 从有限几何到程序

| 阶段 | 文件及关键结论 |
|---|---|
| 用升幂系数向量构造有限域、检查不可约性、计算输入嵌入 | [VectorField](BinaryCircle/VectorField.lean)、[Rabin](BinaryCircle/Rabin.lean)、[SmallModels](BinaryCircle/SmallModels.lean)、[Initialize](BinaryCircle/Initialize.lean) |
| 提取 Lang 点、构造同源与辅助域上的商坐标 | [Prepare](BinaryTwo/Prepare.lean)、[QuotientFibres](BinaryHecke/QuotientFibres.lean)、[FiniteQuotient](BinaryCircle/FiniteQuotient.lean) |
| 用有限点和四点截面计算圆的系数 | [FinitePlan](BinaryCircle/FinitePlan.lean)、[PlaneExists](BinaryCircle/PlaneExists.lean)、[PlaneExtract](BinaryCircle/PlaneExtract.lean) |
| 在实际函数域上构造除子权，证明真解存在 | [WeightConcrete](BinaryCircle/WeightConcrete.lean) 中的 `BinaryCircle.Nu.Extension.weighted_sections` |
| 用一套投影的割线、切平面和混合内积证明比例性 | [Comparison](BinarySecant/Comparison.lean) 中的 `secant_minor` 和 `finite_minor` |
| 在合数模数上求原始投影，证明其自由秩为一 | [Projected](BinarySecant/Projected.lean)、[RankPlan](BinarySecant/RankPlan.lean) |
| 消去未知加法偏移，分别恢复两个输入的幂 | [RatioReport](BinarySecant/RatioReport.lean)、[FastDirect](BinaryTwo/FastDirect.lean) |
| 联立曲线、矩阵、译码和最终报告 | [Engine](BinarySecant/Engine.lean) 的 `Prepared.relations`、[Universal](BinarySecant/Universal.lean) 的 `run` |

对选好的曲线，`Prepared.relations` 不再要求任何额外除子或交叉比例假设。程序对单个奇陪集代表 $b\notin 2T_1$ 建立圆方程，保留所有标量位置的单图方程。秩证明只控制 $2T_1\setminus\{0\}$ 上的投影。辅助坐标上的解无需唯一。对数表中共同的加法偏移由取比值消去。

## 单带图灵机定理

### 独立命题

[PublicStatement.lean](BinaryPT/PublicStatement.lean) 先量化固定的自然数 $a,s,k$ 和转移表 `M : Turing.TM0.Machine (Fin (a+3)) (Fin (s+1))`，再量化任意输入串 $w$。初态为 0。纸带符号 0 为空白，1、2 分别代表比特 0、1。命题要求机器在 $(|w|+2)^k$ 次单带转移以内停机，整条输出带等于给定位串的标准纸带，读写头指向输出开头。下一次转移必须未定义。

模多项式、底数、目标分别记为 $f,g,h$。在合法输入上，报告的周期 $e$ 必须是满足 $f \mid g^e-1$ 的最小正整数。若有解，报告最小的 $j$，满足 $0\le j<e$ 和 $f\mid g^j-h$。无解时，要求对每个 $j\ge 0$ 均有 $f\nmid g^j-h$，并且 $f\nmid h^e-1$。不合法的位串恰好得到拒绝码。

[PublicArithmetic.lean](BinaryPT/PublicArithmetic.lean) 将商域里的幂等式转回上述多项式整除关系。[TapeRelabel.lean](BinaryPT/TapeRelabel.lean) 用自然数区间为纸带字母和状态编号，每次原转移对应一次编号后的转移。[Solve.lean](BinaryPT/Solve.lean) 组合两项证明。可在本目录用 `lake env lean BinaryPT/PublicStatement.lean` 单独检查命题的形式，用 `lake build BinaryPT.Solve` 构建证明。七项公开定义的展开记录见 [statement.txt](verification/pt/statement.txt)。

### 输入输出协议

[Raw.lean](BinaryPT/Raw.lean) 采用无头二进制串。将定义多项式的 $n+1$ 位、底数的 $n$ 位和目标的 $n$ 位依次拼接，每段都从常数项写起。次数从非空串的总长度 $N$ 推出，为 $\lfloor (N-1)/3\rfloor$。空串和长度不合规格的串都会被拒绝。无需域表、额外证据或预计算结果。输入第一个符号位于读写头下。

[输出编码](BinaryPT/TapeStatement.lean) 使用两位记号。记 $D(v)$ 为自然数 $v$ 的无前导零二进制展开，低位在先，每一位 $b$ 替换为 `1b`，最后附 `00`。特别地 $D(0)$ 只有 `00`。以下分隔空格仅供阅读。

| 输出含义 | 位串 |
|---|---|
| 输入非法 | `00` |
| 阶为 $p$，没有解 | `0101` $D(p)$ `0000` |
| 阶为 $p$，最小指数为 $j$ | `0101` $D(p)$ `01` $D(j)$ `0000` |

在 `formal/` 下运行 `lake env lean ExamplesPT.lean` 可以检查七组原始位串。例如 `11001 0100 1101` 给出阶 15、指数 7，`11001 0001 0100` 给出阶 5、无解。两者都实际执行 [Raw.result](BinaryPT/Raw.lean)，并单独在栈机与单带机上执行输入打包子程序。日志最后一项是打包所用的单带步数。完整求解机由 Lean 中的存在性定理给出，没有将其完整转移表展开作模拟。

### 时间界的推导

1. [Syntax](BinaryPT/Syntax.lean) 定义有限树程序。对一次有界运行，同时限制所有中间树的二进制宽度和每个循环的次数。[Types](BinaryPT/Types.lean) 中 `P X v` 先量化一个程序和一个指数，再量化输入。分支、列表遍历和按值循环的闭包从这些运行规则证明。大整数的位宽界与数值界分开使用。
2. [Algorithm.uniform](BinaryPT/Algorithm.lean) 将原始输入的验证、实际小域搜索、标记多项式、迹分裂与嵌入、曲线点、单图圆方程、合数模消元、两次译码及小素数幂归并合成一个有界程序。正确性允许改用产生同一报告的求值顺序。例如实际输入上由 `Prepared.complete` 保证接受，程序可直接计算接受分支。证明不需要把整个大域作为表列出。
3. [Arithmetic](BinaryPT/Arithmetic.lean) 与 [SemanticsMachine](BinaryPT/SemanticsMachine.lean) 将运算及循环编译为有限控制的二进制栈机。一步只能观察每个栈的顶端两位，并对每个栈执行一次局部编辑。整数算术也必须由此类步骤实现。输入打包后以及程序结束时，辅助栈均有明确的状态约束。
4. [TapeControl](BinaryPT/TapeControl.lean) 把各栈相同深度的位对齐为一个有限字母表的符号。[TapeSimulate](BinaryPT/TapeSimulate.lean) 证明长度 $N$ 的原始输入上，$t$ 次栈机步骤可由至多 $3t(N+t+3)$ 次单带步骤模拟。[ComputesWithin](BinaryPT/TapeStatement.lean) 要求逐次执行到某个预算内的步数，恰好得到规定的整条输出带，读写头回到输出开头，下一次转移未定义。[主定理](BinaryPT/Main.lean) 同时给出 Mathlib 部分求值器 `TM0.eval` 的结果。

`Algorithm.machine` 和 `Algorithm.logarithm` 另给出树程序的计费界。`Raw.stack` 与 `stack_discrete_logarithm` 计局部栈机转移。`BinaryPT.total` 与 `BinaryPT.discrete_logarithm` 直接计单带转移，时间结论不依赖把树操作当作单位时间的约定。

## 算术规模与运行限制

设 $u=2q+2-m$，$r=u/2-1$。[Prepared.dimensions](BinarySecant/RankPlan.lean) 给出实际投影矩阵的列数 $q^2+1+u+r$ 与行数 $u+mu+u(q+1)^2+r$。这里包括显式复制的 $r$ 个投影位置及相应约束。

[RatioBudget.standard](BinarySecant/RatioBudget.lean) 把预算接到实际选中的布局和与 `Result.report` 等价的计数版本。其结论包括以下各项。

| 对象 | 界 |
|---|---|
| 逐行物化的系数请求量 | $2^{73}n^{10}$ |
| 消元的加权日程 | $2^{105}n^{15}$ |
| 任一行前缀处理后的余数基矩阵净负载 | $2^{58}n^9$ 位 |
| 样本读取、缩放和两个目标的后处理日程 | $2^{51}n^6$ |

这里消元的权重为 $n$ 乘读取次数、$n^2$ 乘模乘次数和 $n^3$ 乘最大公因数调用次数之和。计算一个几何系数的代价与请求次数分开。另见 [SmallFieldCost](BinaryCircle/SmallFieldCost.lean)、[VectorPower](BinaryCircle/VectorPower.lean)、[IntegerWidth](BinaryCircle/IntegerWidth.lean)、[TrialSplit](BinaryTwo/TrialSplit.lean)。上述日程没有统一计入有限域和几何映射的每一项实现成本、容器管理与内存分配，也没有对 Lean 生成的机器指令给出总位时界。

标准参数下，第一个 $L>1$ 的次数为 31。这时 $q=4\,194\,304$，按维数公式约有 $1.76\times10^{13}$ 列和 $7.38\times10^{19}$ 行。核验证明不需要实际枚举这张矩阵。小例实际执行的分支与大分支须分开看待。标准 $n=40$ 时 $L=1$，另取 $q=256$ 的缩参实验才有 $L=61681$，见 [DirectDegrees](BinarySecant/DirectDegrees.lean)。

## 九库复核

只用 Python 3 标准库即可离线检查随附的文件哈希、源码模块名、各库审计及重放名单，并将计数与九库总表逐项比对。

```bash
python3 verify-logs.py
```

这个检查只能发现随附文件之间的不一致，不能验证档案来源，也不会重新执行 Lean。若要独立复核证明，请在 Linux 或 WSL 中使用 Bash 与 GNU 核验工具，运行下面的命令。它顺序重放九个库的本地声明，并在同一环境中合并检查所有库的公理依赖。耗时明显长于增量构建。

```bash
bash verify-all.sh
```

若只复核主算法、复乘存在性证明或多项式时间证明，可以分别运行下面的命令。每次先构建依赖，逐声明公理扫描与内核重放仅覆盖命令指定的库。

```bash
bash verify-component.sh Secant
bash verify-component.sh CM
bash verify-component.sh PT
```

还可对最终入口单独进行一次更大的重放，需先完成 `lake build`。

```bash
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose BinaryPT.Solve
```

逐库脚本在各文件的导入环境中重放该文件的声明。上面的 `--fresh` 命令从空环境重放 `BinaryPT.Solve` 及其传递导入，包含主证明用到的 Mathlib 声明。Lean 4.33.1 的 `Lean.Replay` 会跳过 `unsafe` 与 `partial` 声明。独立追踪 `BinaryPT.discrete_logarithm` 的类型和证明体，未在其依赖中发现这两类声明。此前在独立构建目录中对 `BinaryPT.Main` 通过的检查保存在 [fresh-main.txt](verification/pt/fresh-main.txt)。新增公开命题后的 `BinaryPT.Solve` 检查记录见 [fresh.txt](verification/pt/fresh.txt)。它仍使用同一版本的 Lean 内核。下表计数只统计项目模块，不含外部依赖。

`verification/` 下每个库有自己的 `sources.sha256` 和 `check.txt`。根目录对应 `BinaryLog`，其他库使用小写子目录。`verification/public.txt` 和 `verification/cli.txt` 分别记录扩展样例和命令行实测。脚本对源码及固定依赖配置做哈希检查，构建库，逐声明调用 `collectAxioms`，验证选定计算入口的定义依赖，并用 `leanchecker --verbose` 在内核中重放本地模块。声明与定理数是各模块条目数之和，包括私有声明和 Lean 自动生成的辅助声明。例如相同名称的方程定理可以在不同模块中出现。本次 23929 个声明条目共涉及 23737 个不同的声明名。九库共有 93 条 `partial` 条目，均为编译器生成的 `._unsafe_rec`，没有 `unsafe` 条目。脚本另比对源模块、公理审计和重放三份名单。重放使用相同版本的 Lean 内核。允许的传递公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

[RouteSecant.lean](RouteSecant.lean) 直接从 `BinarySecant.run` 检查解析、选域、求根、圆矩阵、消元、验证和两次幂恢复所用的定义。检查跳过定理证明、命题定义和类型标注，拒绝所遍历的计算定义中出现 `orderOf`、`Nat.factorization`、`Classical.choice` 和抽象投影的对数或生成元。[RouteCM.lean](RouteCM.lean) 在加载复乘证明后重复这一检查，并禁止计算定义引用 `BinaryCM` 中的任何声明。此静态检查可揭示误用预先给定对数等问题。它不估计每项操作的代价。

[RoutePT.lean](RoutePT.lean) 核查程序语法和编辑指令的构造子，核查求值器、栈机步进、单带转移、原始位串接口的定义依赖，另沿定理证明检查从单带定理回到算术消除、实际算法各阶段和曲线存在性证明的引用。前者检查运行时定义，后者只核对证明结构。时间上界由 Lean 内核检查相应定理。

此外，`RoutePT` 要求 `BinaryDLP.polynomial_time` 的类型恰为 `BinaryDLP.PolynomialTime`，并检查独立命题的直接导入仅为 Lean 的 `Init` 和 Mathlib。按 Lean 的 `ConstantInfo.getUsedConstantsAsSet` 传递追踪类型和可用定义体，独立命题的闭包涉及 6823 个名字，其中 11 个项目名字全部来自 `PublicStatement`。定理的类型和证明体合计涉及 78750 个名字，其中 8766 个来自本项目。两个闭包中均未发现 `unsafe` 或 `partial` 声明。闭包计数包含外部依赖，详见 [PT 检查记录](verification/pt/check.txt)。

| 库 | 模块数 | 声明数 | 其中定理数 | 主要用途 |
|---|---:|---:|---:|---|
| `BinaryLog` | 48 | 1499 | 1084 | 公共幂译码、线性代数、可验证建议表 |
| `BinaryKummer` | 60 | 1427 | 1121 | Kummer 参数族、投影与呈示 |
| `BinaryHecke` | 173 | 5035 | 3487 | 椭圆曲线、商映射和较早的 Hecke 方案 |
| `BinaryHermite` | 71 | 1894 | 1412 | Hermite 译码与公共算术归约 |
| `BinaryTwo` | 55 | 1462 | 1115 | 两次插值的幂恢复 |
| `BinaryCircle` | 250 | 7072 | 4665 | 有限域构造、几何函数、双图方案 |
| `BinarySecant` | 104 | 1794 | 1382 | 单图割线证明与统一算法 |
| `BinaryCM` | 41 | 519 | 423 | 复乘、约化与无外部几何假设的正确性定理 |
| `BinaryPT` | 147 | 3227 | 2298 | 有界树程序、二进制栈机、单带图灵机和独立命题 |
| 合计 | 949 | 23929 | 16987 | |

各库保留了不同发展阶段的结果。早期方案的定理前提各不相同。例如，双图程序的 `Universal.Inputs` 仍要求双图几何论证的输入。`BinaryCM.discrete_logarithm` 依赖单图程序和上述特定迹区间的曲线存在性定理。`BinaryPT.discrete_logarithm` 进一步依赖该程序输出的统一计算证明与逐步单带模拟。公开定理经 `BinaryPT.one_tape` 与 `Raw.correct` 接入这两条证明。`verification/all.txt` 记录 [AuditAll.lean](AuditAll.lean) 在同一环境中加载九库后的合并检查。
