# 共享方向的带符号直线压缩

[Pauli.lean](Pauli.lean) 证明 [folding.tex](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/folding.tex) 中引理 `lem:fold` 使用的直线求和估计，覆盖归一化投影和直接求和。该证明针对一次投影，完整 Las Vegas 算法的时间和空间另在论文中分析。

## 主定理

令 \(K\) 为特征二的有限域，\(a=|K|\ge 2\)。取任意非空有限指标集 \(J\)，写 \(X=K^J\) 和 \(N=a^{|J|}\)。系数域 \(F\) 满足 \(2\ne 0\)，可以是无限域。对任意 \(F\) 线性子空间 \(V\subseteq F^X\)，令 \(r=\dim_F V\)，则

\[
  \mathbb E_{v\ne0}\,\mathbb E_{u\cdot v=0}\,\mathbb E_{\lambda\in K}
  \left[r-\dim_F P_{v,u,\lambda}V\right]
  \le 10 a r\,(r/N)^{1/(a-1)}.
\]

三个期望都是有限均匀平均。第二次抽样依赖第一次抽得的 \(v\)。取 \(J=\mathrm{Fin}\,h\) 即得到 \(h\ge 1\) 的陈述。Lean 中 `rdim` 表示将自然数维数转成实数。指数为实数，零维子空间也包含在结论中。

* `Pauli.expected_loss_all` 使用归一化投影 `Pauli.project`。定理 `Pauli.project_rank` 另证其秩为 \(N/a\)。
* `Pauli.expected_fold_loss_all` 允许对每个非零 \(v\) 任取 \(Kv\) 的线性补空间 \(W(v)\)。`Pauli.foldMap` 为每条仿射直线保留一个输出坐标，以直线与补空间的交点为索引，实际输出为
  \[
    (Pf)(z)=\sum_{t\in K}
      (-1)^{\operatorname{Tr}_{K/\mathbb F_2}(t(\lambda+u\cdot z))}
      f(z+tv),\qquad z\in W(v).
  \]
  `Pauli.ker_foldMap` 和 `Pauli.restrict_rank` 分别给出核相等与任意子空间上像维数相等。

对于 \(a\ge4\)，可直接使用 `Pauli.expected_loss` 与 `Pauli.expected_fold_loss`。当 \(a=2\) 时，`Pauli.expected_loss_two` 还给出更紧的界 \(2r^2/N\)。

## 证明结构

| 文件 | 核心结论 |
|---|---|
| [PauliBasic.lean](PauliBasic.lean) | 定义子空间作用、射影作用律、不可约性、逐方向亏损和平均亏损。 |
| [PauliIntersection.lean](PauliIntersection.lean) | `intersection_bound` 控制平均交维数。对平均交维数减去 \(\dim A\dim B/N\) 所得的超模函数取极大值，避免除以零维数。 |
| [PauliTwo.lean](PauliTwo.lean) | `defect_two` 对标签 \(0,1\) 直接将直和亏损化成交维数。`binary_card` 验证有限特征二域的基数为二或至少为四。 |
| [PauliDefect.lean](PauliDefect.lean) | `defect_supermodular` 使用和空间像的等式、交空间像的包含关系与维数公式。`common_shift` 对一个共同平移参数取平均，每个非零乘子分别给出置换。 |
| [PauliCycle.lean](PauliCycle.lean) | `StepRule.partial_cycle` 按已经固定过的标签集合归纳。`StepRule.cycle` 给出每轮分量增长因子 \(2^{a-1}\)。`StepRule.iterate` 给出任意完整轮数的几何误差和。 |
| [PauliNumeric.lean](PauliNumeric.lean) | `numeric_bound` 用相邻二次幂夹住目标实根以选择轮数，包含零轮。 |
| [PauliBound.lean](PauliBound.lean) | `defect_bound` 将以上结果合成，结论适用于各分量不同的子空间族。`conditioned_bound` 最后才限制方向事件。 |
| [PauliWalsh.lean](PauliWalsh.lean) | 用绝对迹定义符号，证明平移调制的射影作用律与不可约性。 |
| [PauliProjection.lean](PauliProjection.lean) | 计算正交相位数，证明投影分解、条件亏损恒等式和单坐标直线求和的秩。 |
| [PauliSampling.lean](PauliSampling.lean) | `sample_eq_good` 证明逐步抽样与在合格方向对上作均匀平均完全相同。 |
| [Pauli.lean](Pauli.lean) | 实例化交维数估计、无条件亏损界、归一化投影损失界与论文的直线求和引理。 |

证明只用有限求和和代数维数。所有标签共享同一方向。循环放大中选择的辅助平移用于证明，采样实验只需选择 \(v,u,\lambda\)。本目录覆盖弱指数 \(1/(a-1)\) 的单步结果。

## 独立复验

从仓库根目录执行

```bash
bash extra/pauli.sh
```

脚本通过 `formal/` 的 `lake env` 取已有的 Lean 与 mathlib 环境。它将新建空临时目录，按依赖顺序编译全部模块，把警告作为错误，并运行 [PauliAudit.lean](PauliAudit.lean)。该审计逐条检查本支线的全部声明，包括私有辅助引理，拒绝本地公理及标准三项 `propext`、`Classical.choice`、`Quot.sound` 以外的公理依赖。

[无缓存重建环境下的记录](pauli.log)包含 11 个模块、215 条声明及 179 条定理。默认运行结束即删除临时构建目录。本目录的 Lean 源仅导入 mathlib 和同目录模块，独立于 `formal/` 的各个库。
