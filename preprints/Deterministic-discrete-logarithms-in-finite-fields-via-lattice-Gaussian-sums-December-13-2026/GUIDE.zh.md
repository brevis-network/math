# 如何复核有限域离散对数的多项式空间算法

[英文预印本 v2.4](paper.pdf) · [简证](short-proof.md) · [Lean 证明索引](../../lean/dlog/README.md) · [数值实验](../../experiments/dlog/MOMENTS.md) · [版本记录](https://github.com/kzoacn/math/blob/dlog-v2.4/history.md)

给定素数 $p$、首一不可约多项式 $f$ 和幂基表示的两个非零元素 $g,h$，记 $q=p^{\deg f}$。目标是求出使 $g^x=h$ 的最小非负整数，或判定无解。输入无需给出 $g$ 的阶或 $q-1$ 的分解。

[定理 1.1](build/introduction.tex) 给出的确定性最坏情形位时间上界为 $L_q[1/2,2\sqrt{6}]$，工作空间为 $(\log q)^{O(1)}$ 位。v2.3 保留了这两个上界。该版补充了前人工作、积分算法、自适应阶数的 Lean 证明和数值复核。v2.4 在首页及引用元数据中列出作者单位 Tsinghua University，正文、证明和实验与 v2.3 相同。

## 从一个小例子读起

在四元域中取 $g=h=1$。前两个指数 $0,1$ 都满足等式，但在特征二的域里 $1+1=0$。若直接对域中的指示函数求和，结果会把两次命中和零次命中混淆。

[第 2 节](build/search.tex) 把计算提升到特征为 $q$ 的 Galois 环。对 $U\le q-1$，前缀计数

$$
\mathcal H(U)=\#\{0\le i<U:g^i=h\}
$$

严格小于 $q$，所以模 $q$ 的余数唯一确定这个整数。例子中的计数在模四时等于二。先检查全区间，再对第一个正计数做二分，即可恢复最小指数。

## 论文中最需要核对的三处

1. [第 3 节](build/reconstruction.tex) 解释为什么每个辅助素数只需求一个标量值。重点看式 (3.6) 在重根处仍成立的原因，以及式 (3.8) 给带符号重建留下的舍入余量。
2. [第 6 节](build/lattice.tex) 给一组移动中心选取同一个参考球。第 6.3 节同时计算内部节点和叶子的开销，第 6.4 节再用位移上界控制整个积分区域的截断误差。
3. [第 7.2 节](build/integration.tex) 先恢复未乘以 $\pi'$ 的二次型各阶积分矩，再用式 (7.7) 代入有理数 $\pi'$。高阶项可能相互抵消，因此需要逐项估计幅度。只控制总和不足以确定每一行的带符号整数。

## 哪些结论已经形式化

| 待核对的结论 | 证据与范围 |
| --- | --- |
| 对所有承诺输入返回正确答案 | [原求解器](../../lean/dlog/DLog/Polyspace/DiscreteLog.lean#L51) 和 [自适应求解器](../../lean/dlog/DLog/Polyspace/MomentTransform.lean#L162) 给出相同的最小指数或无解结论。中间近似值可以不同。 |
| 加权运算量及块模数位长 | [自适应版本的主定理](../../lean/dlog/DLog/Polyspace/MomentTransform.lean#L181) 给出渐近加权界和块大小界。 |
| 局部存储 | [矩阵编码](../../lean/dlog/verification/MomentWorkspace.lean) 约束递归栈内的模矩阵数据量。[递推顺序](../../lean/dlog/verification/MomentLayers.lean) 说明在给定局部递推式时何以只需两层。 |
| 完整位时间与峰值工作空间 | [第 8 节](build/cost.tex) 和[附录 A](build/reduction.tex) 给出书面论证。一般有限域外层使用 Mathlib 的不可计算商环定义。Python、FLINT 和机器内存行为由实验另行检查。 |

## 怎样看实验数字

表 2 的两个例子都完成了单长轴求和。双长轴例子只比较了 32 个四维积分单元。三元域和四元域的 13 组输入特意让两点区间走连续积分分支。默认参数下自然出现长轴的完整离散对数求解尚无计时。

9,215 阶单元的两种实测遍历都采用延后代入标量的方法。整向量和两层递推的进程峰值分别为 4,125,932 KiB 和 363,924 KiB，返回的整数相同。另一个对比涉及模数位长，较大的 85,212,246 位仅由参数计算得出，实际运行使用 301,253 位。[原始输出](../../experiments/dlog/verification/moment-cell.txt) · [内存记录](../../experiments/dlog/verification/moment-memory.txt)

在项目源码包根目录，按[英文复现说明](README.md#reproduction)安装依赖后运行

~~~bash
make RESULT=dlog test check-results check-paper
make RESULT=dlog check-moments MOMENT_WORKERS=4
make RESULT=dlog check-lean
(cd lean/dlog && lake env python3 -B verification/check_moments.py)
~~~

第一行重建数据表和论文。第二行独立复跑长时间数值实验。最后两行检查 Lean 证明，并比较两种实现对 53 个复积分矩的有理数计算结果。
