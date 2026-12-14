# 仅由域运算得到标准输入

给定特征二有限域 $K$ 的非零元素 $g,h$，只允许加法、乘法和相等性测试。输入元素可以是标签。记 $d=[\mathbb F_2(g):\mathbb F_2]$。[完整定理](BlackReduction.lean)与[应用入口](BlackSolve.lean)给出以下保证。

1. [转换程序](BlackPrepare.lean)以 $g,h$ 和循环上限为参数，查询数至多为 $3d^2+17d$。上限只要不小于 $d$ 即可，$|K|=2^n$ 时可直接用 $n$。标签类型没有任何类型类约束。程序仅通过 [Calls](BlackCalls.lean) 中的三种查询操作标签。零、一均由程序得到。
2. 转换结果由标志和长度 $3d+1$ 的合法系数词组成。调用主定理中同一台单带机一次，执行至多 $(3d+3)^k$ 个转移。读出结果后，[finish](BlackAnswer.lean)根据标志保存阶和最小指数或给出无解报告，结论直接用 $K$ 中的乘方、`orderOf` 和位串表达。
3. 上述两个计数分开。单带时间界从写好转换结果开始，标签操作的实际位成本取决于域的外部实现。若只需不设上限的返回循环，在第一次 $g^{2^i}=g$ 时立即退出即可。Lean 的陈述量化了每个足够大的上限。Python 版默认不需要上限。

## 公式

连续平方得到 $a_i=g^{2^i}$。首次回到 $g$ 的正下标就是 $d$。零为 $g+g$，一为 $g^{2^d-1}$。若 $h^{2^d}=h$，取 $u=h$。否则取 $u=1$，以便仍能算出 $g$ 的精确阶 $e$。后一种情况下，$e\mid 2^d-1$ 推出 $h^e\ne1$。

取 $w=\prod_{1\le i<d}(g+a_i)$ 和 $c=uw^{2^d-2}$。在下式中所有系数平方后不变，因为该操作循环置换共轭点。

$$
 P(T)=\prod_{0\le i<d}(T+a_i),\qquad
 U(T)=\sum_{0\le i<d}c^{2^i}\prod_{0\le j<d,\ j\ne i}(T+a_j).
$$

$P$ 是 $g$ 的最小多项式。$U(g)=cw=u$，且 $\deg U<d$。用相等测试读出各系数为零或一。底数在此幂基中是 $T$，若 $d=1$ 则为 $1$。[数学证明](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/opaque.tex)还给出平衡乘积树变体，查询数为 $\widetilde O(d)$。该变体的复杂度是手工分析。

| 证明环节 | 对应文件 |
|---|---|
| 轨道与不可约性 | [BlackDefs](BlackDefs.lean) · [BlackModulus](BlackModulus.lean) |
| 轨道插值和归一化 | [BlackInterpolation](BlackInterpolation.lean) · [BlackScale](BlackScale.lean) |
| 成对更新两个系数列表 | [BlackRows](BlackRows.lean) · [BlackComputeRows](BlackComputeRows.lean) |
| 首次返回与系数读出 | [BlackFind](BlackFind.lean) · [BlackBits](BlackBits.lean) |

## 只允许相等测试分支时的下界

令 $|K|=2^d$，$d\ge3$，固定一个生成元，目标遍历非零元素。标签本身不能读位。允许任意预先给定、与目标无关的域常数，以及免费的寄存器仿射组合。若一个确定性决策树对每个目标都给出正确指数，那么至少存在一个非零目标，使乘积与相等测试合计达 $2d-1$ 次。这个下界仅限于上述运算模型。

* [BlackRegisters](BlackRegisters.lean) 的 `RegisterTree.hard_target` 给出下界。经过 $m$ 次乘法，任意寄存器在该分支上是目标的次数不超过 $2^m$ 的多项式。
* [BlackDecision](BlackDecision.lean) 允许在该次数范围内直接指定任何多项式，一步就能测试它在目标上是否为零。一条测试的两个分支中，至少一支至多保留 $2^m$ 个不同候选。这包括恒零多项式的情形。
* [BlackLower](BlackLower.lean) 证明剩余 $t$ 步时，可区分的目标数至多为 $2^t$，同时当 $s=m+t>0$ 时至多为 $2^{\lfloor s/2\rfloor}+2^{\lfloor(s-1)/2\rfloor}$。
* [BlackTrace](BlackTrace.lean) 和 [BlackRegUpper](BlackRegUpper.lean) 先做 $d-1$ 次平方，再对共享的平方结果作 $d$ 次迹坐标测试，恰好达到 $2d-1$。在免费仿射运算模型里不需要更多乘法。
* [BlackFlags](BlackFlags.lean) 的另一种构造用 $y\mapsto y(y+c)$ 逐次把一个加性子空间缩小一半，逆向每步比较一次，仍恰好 $2d-1$ 次乘积与相等测试。若树的每个节点能使用任意预定常数，连同加法共 $3d-2$ 次。整棵树可以是指数规模。论文另证固定底数时可用多项式规模三角表做到 $d-1$ 次乘积、$d$ 次测试及 $O(d^2)$ 次加法。
* [BlackSharp](BlackSharp.lean) 证明在允许直接指定测试多项式的加强模型里，$2d-1$ 步甚至足以得到任意函数。该上界只按一次计费每个多项式判零，不包含逐项生成或求值的工作。

## 运行和核验

在项目根目录执行，Lean 使用 [formal](../formal/README.md) 锁定的依赖。

```bash
(cd formal && lake build BinaryPT.Solve)
bash oracle/check.sh
python3 -BS tests/check_opaque.py
```

若设置 `ORACLE_REPLAY=1`，脚本另从空环境重放含所有测试定理的模块。见[核验记录](check.log)。[声明审计](BlackAudit.lean)覆盖本目录 20 个模块的 773 条声明及其中 460 条定理。`BlackDLP.prepareInput` 无公理依赖。正确性和下界只依赖 Lean 的三项标准公理。这里的辅助定理独立检查，主定理的导出包只包含该主定理需要的声明。

[Python 示例](../../../experiments/binary-dlog/reference/opaque.py)额外检查两输入非零。构造标签时可以让同一元素的两次出现拿到两个不同的对象。[回归测试](../../../experiments/binary-dlog/tests/check_opaque.py)禁止直接测试标签的真值或比较两个标签，遍历 $1\le n\le6$ 的 5,214 对非零输入，独立复核系数、三种分支与全部查询计数，见[记录](../../../experiments/binary-dlog/tests/logs/check-opaque.log)。
