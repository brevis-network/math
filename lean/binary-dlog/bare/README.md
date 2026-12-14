# 只用 Lean 基础库陈述的单带离散对数问题

推荐从 [BitDLPStatement.lean](BitDLPStatement.lean) 开始。文件共 101 行，唯一导入是 Lean 隐式附带的 `Init`。没有 Mathlib 定义或求解算法。每个有限字是布尔列表，常数项在前，末尾自动补零。乘法的第 $i$ 位是 $i+1$ 项逐位与的异或和。

有效输入是长度 $3n+1$ 的三个连续区块。模多项式 $f$ 次数为 $n>0$，任何多项式分解中必有一个因子等于 $1$。另外两段 $g,h$ 每段各有 $n$ 位，均非零。模 $f$ 的等式 $g^j=h$ 直接要求有一个有限的商字 $t$，使每一位都符合 $g^j+h=ft$。正确输出给出最小正周期 $e$ 以及最小非负指数，或给出该周期并保证没有指数且 $h^e\ne1$。无效输入恰好输出 `00`。

机器只有固定个数的状态和符号，空白为 $0$，两种输入位编码为 $1,2$。带格由整数索引。一步只能向左、向右或原处写一个符号，并更新控制状态。无指令表示停机。输出从停机时的读写头开始，其他格必须为空白。定理要求同一个有限转移表在每个输入 $w$ 上于 $(|w|+2)^k$ 次转移内停机。

## 等价性和证明

* [卷积](BitDLPArithmetic.lean)、[有效性](BitDLPValid.lean)、[数字](BitDLPNumbers.lean)和[答案](BitDLPBridge.lean)逐项给出与 [Mathlib 版](../formal/BinaryPT/PublicStatement.lean)的等价。常数 $1$ 也满足 `NoFactors`，由 $n>0$ 和首项为 $1$ 排除。
* [正向模拟](BitDLPTape.lean)和[反向模拟](BitDLPReverse.lean)保持字母表、状态数、时间指数和实际步数不变。`run_iff` 适用于任意输入和任意给定步数。
* [BitDLPEquivalence.lean](BitDLPEquivalence.lean) 在没有导入求解定理的情况下证明 `BitDLP.PolynomialTime ↔ BinaryDLP.PolynomialTime`。还证明每个正次数都有合法输入、每对非零剩余类都可表示、数字与输入可唯一解析、输出唯一以及商域中的含义。
* [BitDLPSolve.lean](BitDLPSolve.lean) 使用既有单带证明和正向模拟，得到 `BitDLP.polynomial_time : BitDLP.PolynomialTime`。两种题目表述共用算法和主证明。反向推导独立复验，无需加入最终定理的依赖。

## 从源码复核

仅阅读题目不需要 Lake 或 Mathlib。安装 Lean 4.33.1 后，在本项目根目录可执行第一行。检验证明需要按[说明](../formal/README.md)准备依赖。

```bash
(cd formal && LEAN_PATH= lean -DwarningAsError=true ../bare/BitDLPStatement.lean)
(cd formal && lake build BinaryPT.Solve)
bash bare/check.sh
BITDLP_REPLAY=1 bash bare/check.sh
```

最后两条任选一条。后一条还从空环境用 Lean 4.33.1 重放逐位入口，见[重放记录](logs/replay.log)。[依赖检查](BitDLPAudit.lean)验证题目只引用本文件和 `Init`。[本地编译](logs/build.log)和[基于无缓存重建的编译](logs/clean-build.log)均通过。逐位题目可达 675 个名称，整个证明可达 78,874 个名称，依赖中无 `unsafe` 或 `partial`，公理限于 `propext`、`Classical.choice`、`Quot.sound`。

## 检查导出文件

可使用含 `output/bitproof/` 的逐位证明包，或直接取[该目录](../output/bitproof/)的压缩文件和摘要。下例第一行核实摘要、题目完整前缀和定理类型，最后两行指定路径并运行外部类型检查。版本信息和编译方法见[共享检查说明](../checks/README.md)。

```bash
DLP_STATEMENT=BitDLP bash checks/external.sh output/bitproof compare
checkers="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
DLP_STATEMENT=BitDLP PATH="$checkers:$PATH" bash checks/external.sh output/bitproof nanoda
```

如需自己生成导出，使用 `bash bare/check.sh /path/to/lean4export /path/to/new-output`。题目在只含 `BitDLPStatement` 自身和 Lean 系统库的路径下单独导出。它的 1,222,419 字节是完整 697,241,833 字节导出的逐字节前缀。按导出格式计数，题目有 715 个声明，全部证明有 79,816 个声明，包括 60,045 个定理。与直接追踪依赖的计数差异见[说明](../checks/README.md)。

[第一次导出](exports.sha256)和[重建导出](clean-exports.sha256)的题目完全相同，完整导出仅在三处局部绑定变量的自动名称后缀相差一个字节。见[逐记录比较](logs/compare-builds.log)。六种检查配置分别接受了[第一次](logs/external.log)和[重建](logs/clean-external.log)的完整证明。它们共享部分实现和理论基础。

上述检查只覆盖单带多项式时间定理。[元素标签的转换](../oracle/README.md)及[带符号直线压缩](../extra/pauli.md)另有核验。
