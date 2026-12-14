# 二元有限域离散对数的显式单带时间界

## 结论

可以取

$$
\boxed{k=2^{2^{1139}}}.
$$

[独立的定量镜像](../../../lean/binary-dlog/priced/README.md) 中有两个带数值的 Lean 定理，均无外部数学前提。

* [`BinaryDLP.Fixed.bit_bound`](../../../lean/binary-dlog/priced/kernel/PriceNumber.lean) 给出一台有限字母表、有限状态的确定性单带机。对所有长度为 $N$ 的二进制输入，它在 $(N+2)^k$ 次基本转移内停机，最后的磁带满足 [公开规格](../../../lean/binary-dlog/formal/BinaryPT/PublicStatement.lean) 的 `Correct`。这包括对非法输入的拒绝。
* 同文件的 `BinaryDLP.Fixed.degree_bound` 专门处理合法的 $n$ 次输入。模多项式和两个域元素的升幂系数表长度为 $n+1,n,n$，故 $N+2=3n+3$。结论直接给出步数上界 $(3n+3)^k$ 和 `Answer`。其中包括底数的阶、存在解时的最小非负指数，以及无解时的判据。

计数对象是 Mathlib 中 `Turing.TM0.step` 的迭代次数。次数极大，此结果只说明一个明确的统一上界，无法据此判断实用速度。全过程只检查静态证明，没有执行离散对数实例。

## 如何保留次数

原工程 [Types.lean](../../../lean/binary-dlog/formal/BinaryPT/Types.lean) 的 `P`、`Small`、`Bounded` 以及 [Compiled](../../../lean/binary-dlog/formal/BinaryPT/SemanticsCompiled.lean) 把次数放在 `Prop` 的存在量词中。Lean 编译可执行定义时会擦除这些证明。选择一个存在见证本身也不能导出可复核的数字。

[镜像生成程序](../../../lean/binary-dlog/priced/make.py) 在临时目录中将有关存在量词改为依赖对，将包含这类见证的合取改为积。原有树语法、执行关系和已经编译的数学库直接复用。字面量采用统一的树宽上界 64，每个调用点由 Lean 证明，包含系数位、有限标号和很短的列表。若干函数相等的改写移入证明分量。镜像的公开规格源文件与原文件逐字节相同。它自己的声明与原证书层同名，应独立加载。

设 $p$ 是镜像中 `Raw.computed.1` 给出的固定程序，$A$ 是 `Raw.computed.2.1`，$H$ 是 $p$ 的语法树深度，基本指令深度为零。输入树 $x$ 上的轨迹界是 $B=(|x|+2)^A$，它控制所有中间结果的二进制宽度和每个循环的迭代次数。将程序编译成固定二进制栈机，$D$ 表示对同一轨迹的步数界 $(B+2)^D$ 中的次数。

## 从局部规则到整棵程序

把程序深度与数值次数分开，是这次降低上界的关键。对程序 $p$，证书 `code p h` 表示 $\operatorname{height}(p)\le h$。对数值 $x$，证书 `number x r` 表示 $x\le2^r$。例如，若 $x\le 2^r$ 和 $y\le 2^s$，则 [基本规则](../../../lean/binary-dlog/priced/kernel/PriceRules.lean) 给出

$$
 \max(x,y)\le 2^{\max(r,s)},\quad
 x+y\le 2^{\max(r,s)+1},\quad
 xy\le 2^{r+s}.
$$

顺序、成对、分支和循环取子程序深度的最大值，再加一。语法树中的循环体只计入一次，执行它的代价由轨迹和编译定理另计。实现用自然数截断减法将最大值写成 $r+(s-r)$，并在 Lean 中证明等价，便于内核直接归约。

[生成器](../../../lean/binary-dlog/priced/kernel/PriceEngine.lean) 为记录中的每个相关字段分别建立成本函数。高阶参数也带有成本函数，证明对满足假设的任意实参都有效。一个输出不引用的参数可以删除。每个函数的定义及其对应的不等式都作为普通 Lean 声明交给内核。生成器仅用来找证明项。输入族中的非可计算索引不会参与最后的数值归约。

[调用入口](../../../lean/binary-dlog/priced/kernel/PriceProof.lean) 生成 556 个定理，另用一条手写的[算术分支规则](../../../lean/binary-dlog/priced/kernel/PriceSpecial.lean)。其中 `Pricer.Rules.BinaryPT.Raw.computed` 最终给出 $H\le h,\ A\le2^r$。这里 $h,r$ 分别是 `Grade.BinaryPT.Raw.computed.out0` 和 `out1`。用 `decide +kernel` 直接验证

$$
          h=23911,\qquad r+(200+4\cdot23911)+5\le2^{1139}.
$$

这是深度上界和对数上界的计算。不能从中推出 $A=2^r$ 或者任何时间下界。

## 从轨迹到单带

[Compiler.lean](../../../lean/binary-dlog/priced/Compiler.lean) 使用 `decide +kernel` 对树程序每种基本运算验证统一次数上界 $2^{164}$。基本程序的编译次数至多 $3\cdot2^{164}$。顺序、成对、条件和循环逐一应用原编译递推，子程序共同上界至少 $2^{200}$ 时，每增一层放大不超过 16 倍。结构归纳得到

$$
D\le 2^{200+4H}.
$$

闭合镜像沿用原有 `PolyBound` 的加法和乘法规则。令

$$
E=(\max(A,2)+1)D,\qquad
c=1+\max(5,4E),\qquad
K=2\max(2,c)+3 .
$$

这里 $E$ 是把轨迹宽度代入编译次数后的指数，$c$ 加上输入打包并将宽度换成原始字长，$K$ 包含单带模拟。[单带定理](../../../lean/binary-dlog/formal/BinaryPT/TapeSimulate.lean) 早已给出栈机步数 $t$ 对应的精确上界 $3t(N+t+3)$。取 $R=N+2$ 和 $U=R^{\max(2,c)}$，则 $t,N+3\le U$，所以上界不超过 $6U^2\le R^K$。[有限状态和磁带符号重编号](../../../lean/binary-dlog/formal/BinaryPT/TapeRelabel.lean) 逐步保持转移。无需另引多带模拟定理。

[Bound.lean](../../../lean/binary-dlog/priced/Bound.lean) 的 `finish_log` 和 `to_log` 给出

$$
 E\le 3\cdot 2^{r+200+4H},\qquad
 K\le 2^{r+200+4H+5}\le 2^{2^{1139}}.
$$

只要先对抽象参数证明第一步，随后用幂的单调性代入具体等级，就无需展开最终的巨大整数。

## 复核与信任边界

先构建原工程，再从仓库根目录执行

```sh
python3 priced/run.py --jobs 2 --replay --fresh
```

脚本把 151 个模块写到全新临时目录，严格构建后运行 [Audit.lean](../../../lean/binary-dlog/priced/Audit.lean)。`--replay` 在各模块的导入环境中逐个重放。`--fresh` 从空环境重放 `QuantPT.PriceNumber` 及其全部依赖。两种重放均用同版本的 Lean 内核。数学结论依赖的是显示的定理和经过检查的证明项。审计遍历类型及证明体，检查数值定理的声明只引用公开规格中的项目定义，证明闭包不含不安全声明、部分定义或证明生成器本身。涉及的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

[完整审计](../../../lean/binary-dlog/priced/logs/Audit.log) 中的最终证明闭包有 81,958 个名称，包含全部 556 个自动生成的规则定理和 1,516 个被引用的等级定义。构建时建议至少留出十余 GiB 内存。一份独立的[单带数值命题](../../../lean/binary-dlog/priced/SingleStatement.lean)将固定指数直接写入步数界。[导出脚本](../../../lean/binary-dlog/priced/export-proof.sh) 可以在构建结束后分别生成命题和证明。

旧版把所有字段都放在同一个余量中，得到 $2^{2^{2^{296999}}}$。为了交叉比较，另加 `--external` 可以重跑[早期外部解释器](../../../lean/binary-dlog/priced/check.py)。它用另一种规则处理投影和组合，两种求值顺序均得到深度等级 23,911、次数上界 $2^{2^{45711}}$。这两个旧界都比现在的内核结果宽得多。新定理的证明不依赖 Python 的数值估计。
