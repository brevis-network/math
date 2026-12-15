# 从有限域曲线计算全群湮灭倍数

[CountAnnihilatorPT](ECSolve/CountAnnihilatorPT.lean) 的 `ECSolve.Count.annihilator_steps` 把输出规范和时间界写在同一条定理里。对输入曲线 $E/\mathbf F_q$，一台固定的确定性二进制栈机在至多 $(\operatorname{size}(q)+3)^d$ 次局部转移内输出整数 $n$，其中 $d$ 与输入无关，且

$$
0<n\le 2(q+1),\qquad \forall P\in E(\mathbf F_q),\quad [n]P=O.
$$

这里 $\operatorname{size}$ 是自然数的二进制位长。程序只用域与曲线，两个输入点可以任意选取。后续算法可用同一个 $n$ 同时消去它们。本节尚未证明 $n$ 恰好等于群阶。

## 入口和假设

| 入口 | 输入和假设 | 结论 |
|---|---|---|
| [recover_spec](ECSolve/CountRecover.lean) | 任意有限域，带可判等实例，长 Weierstrass 方程的判别式非零 | `recover W (Fintype.card K)` 返回上述 $n$ |
| [annihilator_spec](ECSolve/CountAnnihilator.lean) | [CurveInput](ECSolve/PrimaryInput.lean) 给出素数、首一不可约多项式、五个曲线系数和两个点，并满足光滑条件 | 具体输出 `annihilator D` 满足同一规范 |
| [annihilator_pt 和 annihilator_machine](ECSolve/CountAnnihilatorPT.lean) | 同一输入的二进制编码，域元素按幂基存储 | 统一多项式时间程序和可组合的栈机运行定理 |

有效性条件由输入类型保证。没有群阶、点阶、因子分解、额外扭点或子群承诺。代数闭包只用于证明。

## 核验路线

1. [CountKummer](ECSolve/CountKummer.lean) 对所有点证明和、差横坐标的齐次对称公式，覆盖无穷远点、反点和重合点。[CountForm](ECSolve/CountForm.lean) 和 [CountStep](ECSolve/CountStep.lean) 把横坐标写成互素多项式对 $(N,D)$，令 $d=\deg N>\deg D$，零同态用 $(1,0)$。已知差点时，两次多项式整除恢复和点，并得到 $d(A+B)+d(A-B)=2d(A)+2d(B)$。[CountCompose](ECSolve/CountCompose.lean) 证明复合的次数乘法。
2. 设 $F$ 为坐标的 $q$ 次幂同态，$I$ 为恒等同态。[CountFrobenius](ECSolve/CountFrobenius.lean) 把 $Y^q$ 对曲线方程取余，再用取负关系消去 $Y$，得到 $F+I$ 的横坐标模型。这里从未除以二。令 $n=d(F-I)$，则 $0<n\le 2(q+1)$。[CountQuadratic](ECSolve/CountQuadratic.lean) 用四个起始值推得 $2F^2+uI+vF$ 的次数二次式，代入 $u=2q$、$v=-2(q+1-n)$ 后次数为零。由几何点上的倍点满射消去二倍因子，得到
   $F^2+[q]I+[n]F=[q+1]F$。[CountFinite](ECSolve/CountFinite.lean) 将其限制到 $F$ 的有理不动点。
3. [CountMultiples](ECSolve/CountMultiples.lean) 对 $[\ell]$ 在所有仿射输入点证明递推正确，分子次数为 $\ell^2$。[CountTorsion](ECSolve/CountTorsion.lean) 证明 $\ell>1$ 且特征不整除 $\ell$ 时分母非常数，根恰为非零 $\ell$ 扭点的横坐标。若分母为常数，代数闭域上将出现次数为 $\ell^2$ 的单射多项式，其导数必须恒零，与最高次项矛盾。
4. 对每个请求的奇素数 $\ell\nmid q$，[CountDense](ECSolve/CountDense.lean) 生成分母 $g$。[readResidue_eq](ECSolve/TraceRead.lean) 检验 $0\le m<\ell$ 时 $F^2P+[q]P=[q+1-m]FP$，右侧标量按 $\ell$ 取余。非零 $\ell$ 扭点的阶为 $\ell$，故恰好 $m=n\bmod\ell$ 通过。[TraceCRT](ECSolve/TraceCRT.lean) 证明可用小素数的乘积超过 $2(q+1)$，逐次提升唯一恢复 $n$。[requests_length](ECSolve/TraceCRTQuery.lean) 将请求数控制在 $\operatorname{size}(q)+2$ 以内。
5. [CountDensePT](ECSolve/CountDensePT.lean) 用次数界控制每步保存的四个系数表。[traceResidueTotal](ECSolve/TraceReadPT.lean) 和 [TraceCRTCompute](ECSolve/TraceCRTCompute.lean) 接上余数检验及 CRT 扫描。[PrimaryInput](ECSolve/PrimaryInput.lean) 给出显式域运算，[PrimarySize](ECSolve/PrimarySize.lean) 把编码长度控制在 $O(\operatorname{size}(q))$。[TraceCRTBit](ECSolve/TraceCRTBit.lean) 将统一程序落实到有限控制器的局部位转移。[CountDenseCost](ECSolve/CountDenseCost.lean) 和 [cost_readResidue](ECSolve/TraceReadCost.lean) 分别给出生成 $g$ 的 $O(\ell^5)$ 域与列表操作上界及读出的字操作上界。

## 重根和特殊加法分支

[TraceReadCell](ECSolve/TraceReadCell.lean) 将每个表达式约化为 $a(x)+b(x)y$。奇素数扭点的两个纵坐标互异，故表达式在所有几何扭点上为零，当且仅当 $a,b$ 都在 $g$ 的所有根上为零。[TraceReadRoots](ECSolve/TraceReadRoots.lean) 令 $r$ 为系数表长度，以 $g\mid a^r$ 和 $g\mid b^r$ 检验这个条件，允许 $g$ 有重根。

[TraceReadBranch](ECSolve/TraceReadBranch.lean) 在所有样本横坐标都重合时，先检验是否同点，再用切线。否则至少有一个样本可用割线。交叉相乘的等式在其余例外样本上仍为真，反向推理只需要一个合法样本，因为候选的正确性与选哪个非零扭点无关。目标为群单位元时单独检验反点。
