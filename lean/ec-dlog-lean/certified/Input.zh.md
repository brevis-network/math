# 曲线、点与离散对数的二进制编码

[PrimaryInput.lean](ECSolve/PrimaryInput.lean) 定义输入 `ECSolve.Primary.CurveInput`。给定有限域上的光滑 Weierstrass 曲线和两个有理点 $P,Q$，求使 $[j]P=Q$ 的最小非负整数 $j$。若无解则返回 `none`。两个点都允许取无穷远点 $O$。

## 合法输入

域由素数 $p$ 和按幂次递增排列的系数表 $[c_0,\ldots,c_d]$ 给出。表中每项都用 $0,\ldots,p-1$ 的代表，$d\ge 1$，$c_d=1$。多项式 $f(Z)=\sum_{i=0}^d c_i Z^i$ 在 $\mathbb F_p$ 上不可约。

记 $K=\mathbb F_p[Z]/(f)$，$z=Z\bmod f$，$q=p^d$。域元素 $\sum_{i=0}^{d-1}u_iz^i$ 用**恰好 $d$ 个系数** $[u_0,\ldots,u_{d-1}]$ 表示，高位的零也保留。素域可取模多项式 $Z$，系数表为 $[0,1]$。[PrimaryVector.lean](ECSolve/PrimaryVector.lean) 的 `VectorField.equivalence` 证明向量域与上述商域同构。

曲线 $W$ 按 $(a_1,a_2,a_3,a_4,a_6)$ 的顺序存储，要求判别式非零。有限点为满足下式的坐标对。

$$
  y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6.
$$

输入仅含域表示、曲线与两点。次数从系数表长度恢复。素性、不可约性、光滑性和点在曲线上的证明只用于界定合法输入。算法无需曲线阶、基点阶、整数分解或子群成员证明。这里的正确性和时间结论均以合法输入为定义域，对任意损坏的码字未规定处理结果。

## 从数据到码字

[TraceCRTProgram.lean](ECSolve/TraceCRTProgram.lean) 的 `Pack.encode` 先把数据编成树。以 $N(n)$ 表示自然数叶子，以 $B(u,v)$ 表示有序二叉节点。元组一律向右结合。域元素、曲线和点的编码分别见 [PrimaryVectorProgram.lean](ECSolve/PrimaryVectorProgram.lean)、[NormalizePack.lean](ECSolve/NormalizePack.lean)。

| 数据 | 树 |
| --- | --- |
| 自然数或素域代表 $n$ | $N(n)$ |
| 空表 | $N(0)$ |
| 表头 $x$ 与尾表 $xs$ | $B(E(x),E(xs))$ |
| 无穷远点 $O$ | $N(0)$ |
| 有限点 $(x,y)$ | $B(E(x),E(y))$ |
| 域表示 $F$ | $B(N(p),E([c_0,\ldots,c_d]))$ |
| 曲线 $W$ | $E((a_1,a_2,a_3,a_4,a_6))$ |
| 整个输入 $D$ | $B(E(F),B(E(W),B(E(P),E(Q))))$ |

此处 $E$ 表示对应类型的树编码。全部数据按 [TraceCRTMachine.lean](ECSolve/TraceCRTMachine.lean) 的 `Tree.bits` 转成位串 `D.word.bits`。

* 叶子 $N(n)$ 从最低有效位到最高有效位逐位写出。每位 $b$ 写成 `1b`，最后写 `00`。零没有有效位，只有 `00`。例如 $N(2)$ 的码字是 `101100`。
* 节点 $B(u,v)$ 先写 `01`，再依次写出 $u,v$ 的完整码字。

同文件的 `Tree.readBits` 从右向左按二位符号重建树。对于合法输入，`Tree.readBits D.word.bits = [encode D]`。[PrimaryMinimum.lean](ECSolve/PrimaryMinimum.lean) 的 `CurveInput.unique_word` 还证明，若两个码字分别加上任意后缀后相同，则输入相等，后缀也相等。实际程序通过 [PrimaryInput.lean](ECSolve/PrimaryInput.lean) 的 `InputBits` 读取域表示、五个系数、基点与目标点。其 `reader` 对应 `Presentation.read`，读取一个域元素的常数项代表，供特征分量恢复数字。

## 码长的精确下界

树宽的每一单位对应两位。普通叶子宽为 $1+\operatorname{size}(n)$，其中零的二进制长度为零。二叉节点的宽为两个子树宽度之和加一。

* 素数叶子至少宽 3。模多项式系数表至少有两个元素，其中至少一个非零，故表宽至少为 6。域表示至少宽 10。
* 每个域元素至少宽 3，非零元素至少宽 4。光滑曲线的五个系数不能全为零，加上四个元组节点，曲线至少宽 20。
* 两点各至少宽 1。再算上外层三个元组节点，总宽至少 $10+20+1+1+3=35$。

因此，**最短合法输入恰为 70 位**。`CurveInput.minimum_bits` 给出下界和达到下界的例子。取 $p=2$、$f=Z$、曲线 $y^2+y=x^3$ 和 $P=Q=O$。对应的 `CurveInput.shortest` 码字为

~~~text
0101101100010001110000010101000001010000010111000001010000010000010000
~~~

[PrimarySize.lean](ECSolve/PrimarySize.lean) 的 `CurveInput.bits_le` 给出全体输入的上界 $84\operatorname{size}(q)+46$ 位。关键估计是 $d(\operatorname{size}(p)+2)\le4\operatorname{size}(q)$。

## 输出与定理的范围

[Algorithm.lean](ECSolve/Algorithm.lean) 的 `Algorithm.run D` 返回 $(r,x)$。`Algorithm.period` 证明 $r=\operatorname{ord}(P)$，包括无解的情形。`Algorithm.result D` 只返回 $x$。`Algorithm.correct` 给出以下双向结论。

* $x=\texttt{none}$ 当且仅当不存在非负整数 $i$ 使 $[i]P=Q$。
* $x=\texttt{some}\ j$ 当且仅当 $[j]P=Q$ 且每个满足 $[i]P=Q$ 的非负整数 $i$ 都满足 $j\le i$。此时 $0\le j<r$。

`none` 编为 $N(0)$，`some j` 编为 $B(N(j),N(0))$。例如无解的输出是 `00`，最小解为零的输出是 `010000`。若要保留阶，另将整个结果对编码为 $B(N(r),E(x))$。

[PrimaryFull.lean](ECSolve/PrimaryFull.lean) 的 `Primary.reference` 的奇数分量使用逐项前缀计算，`Algorithm.run_eq` 证明它与 `Algorithm.run` 的结果相等。两者的正确性均只要求合法输入。参考程序的输出相等性本身不提供快速前缀的时间界。

[PrimaryStandalone.lean](ECSolve/PrimaryStandalone.lean) 的 `primaryOnly_steps` 为识别并求解基点阶是 $p$ 的幂这一类问题给出独立的多项式位步数界。其外层 `none` 表示基点阶含有别的素因子，内层 `none` 表示离散对数无解。

[Verification.lean](ECSolve/Verification.lean) 中的 `ECSolve.single_tape` 给出完整单带机结论。[AlgorithmBits.lean](ECSolve/AlgorithmBits.lean) 先要求 `PrefixCost Degree.prefixValue`，再由 [NormalizeDegree.lean](ECSolve/NormalizeDegree.lean) 与 [Gauss.lean](ECSolve/Gauss.lean) 的 `Gauss.polynomial` 完成该部分证明。总定理不要求用户提供任何子程序。

单带机从原始位串开始。时间上界只依赖 $q$，其自然对数除以 $\sqrt{\log q\,\log\log q}$ 后趋于某个固定正常数。该版本没有给出这个常数的数值。[Coverage.lean](ECSolve/Coverage.lean) 另证这个计算结论可解释到任意抽象有限域的一切显式表示。

## 六个可复核小例

[PrimaryExamples.lean](ECSolve/PrimaryExamples.lean) 的 `Examples.run` 先试探基点的短周期。成功时以得到的基点阶替代通用湮灭数，再执行相同的分量拆分、求解和 CRT 合并。失败时调用参考程序。定理 `Examples.run_eq` 对每个合法输入证明结果等于 `Primary.reference`。下表记录实际执行 `Examples.run` 的输出。[Shortcut.lean](ECSolve/Shortcut.lean) 提供先做短周期测试、超界再用通用程序的分支。两者的答案相同。

| 例子 | $q$ | 输入位数 | $r$ | $x$ | 输出位串 |
| --- | ---: | ---: | ---: | --- | --- |
| `shortest` | 2 | 70 | 1 | `some 0` | `010000` |
| `noSolution` | 2 | 82 | 1 | `none` | `00` |
| `binary` | 2 | 102 | 2 | `some 1` | `01110000` |
| `anomalous` | 5 | 116 | 5 | `some 3` | `0111110000` |
| `power25` | 25 | 172 | 25 | `some 18` | `0110111010110000` |
| `mixed30` | 27 | 212 | 30 | `some 23` | `0111111110110000` |

`noSolution` 保持最短例的曲线与基点，改取 $Q=(0,0)$。`binary` 在 $y^2+xy+y=x^3+1$ 上取 $P=Q=(1,0)$。`anomalous` 在 $y^2=x^3+3x+2$ 上取 $P=(1,1)$、$Q=(2,4)$。

`power25` 取 $f=Z^2+2$，曲线为 $y^2=x^3+2x+z$，两点为 $P=(1,4+2z)$、$Q=(4,2+4z)$。特征分量有两位，$18=3+3\cdot5$。

`mixed30` 取 $f=Z^3+2Z+1$，曲线为 $y^2=x^3+x^2+z^2$。两点为

$$
  P=(1+z+z^2,\ 2+2z+z^2),\qquad Q=(2z+2z^2,\ 1+2z^2).
$$

恢复的阶为 $2\cdot3\cdot5$，三个分量的解分别为 $1,2,3$，合并后为 $23$。

在已编译本目录模块的 Lean 环境中，可运行以下检查。第二条 `#eval` 的各行依次报告 $q$、输入位数、完整答案和特征分量专用程序的返回值。最外层 `Option` 表示示例坐标是否通过判别式与曲线方程检查。

~~~lean
import ECSolve.PrimaryExamples
open ECSolve.Primary ECSolve.Primary.Examples ECSolve.TraceCRT.BinaryPT

#eval bitString CurveInput.shortest.word.bits
#eval samples.map (Option.map report)
#eval samples.map (Option.map (fun D => bitString (encode (run D).2).bits))
~~~
