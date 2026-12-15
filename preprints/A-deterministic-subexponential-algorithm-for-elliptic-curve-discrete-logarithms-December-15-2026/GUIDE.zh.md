# 椭圆曲线离散对数研究导读

**Kaiyi Zhang · Tsinghua University · 2026 年 12 月 15 日 · 第一版**

[英文论文](paper.pdf) · [四页导读](guide.zh.pdf) · [交互图解](explainer.zh.html) · [证明导读](short-proof.md) · [结果与前提](results.md) · [完整研究索引](supplement/research/README.md) · [可复核材料](../../scripts/ec-dlog/)

将[交互图解](explainer.zh.html)下载到本地，用浏览器打开，即可试算有限域中的权重抵消、逐位恢复和主常数。四页导读中提到的本地目录，对应本页的中文文稿索引。

## 当前结果

给定显式有限域 $\mathbb F_q$、光滑长 Weierstrass 方程和有理点 $P,Q$，求满足 $[i]P=Q$ 的最小非负整数 $i$。没有这样的整数时，算法须判定无解。允许 $P$ 只生成点群的真子群。

在经典确定性最坏位时间模型中，记 $n=3+\lceil\log_2 q\rceil$。下表的 $c$ 指 $\log_2 T\le(c+o(1))\sqrt{n\log_2 n}$。英文稿各项候选结论都计入预处理，工作位为 $2^{O(\sqrt n)}$，均未使用 GRH。

| 输入与任务 | 候选常数 | 阅读位置 |
| --- | --- | --- |
| 任意特征，求最小非负解或判定无解 | $\sqrt{12}\approx3.4641$ | [定理 1.1](build/introduction.tex)，[第 9 节费用合计](build/cost.tex) |
| 特征至少五，判断 $Q\in\langle P\rangle$ | $2$ | [第 10 节](build/membership.tex)，无需预知点阶 |
| 特征至少五，检验给定整数是否恰为点阶 | $2$ | [第 12 节](build/order.tex)，失败时可能仍不知道实际阶 |
| 特征至少五，给定真实阶，求商曲线及指定点的像，或计算核多项式指定位置的值 | $2$ | [第 11 节](build/kernel.tex)，可取固定阶局部展开 |

**一般求解的当前基准仍是 $\sqrt{12}$。** 成员判定给出的是一个布尔值。同一核中的点都映到商曲线原点，单次求值也无法指明点的序号。特征二、三，有合适子域，以及满足小判别式和导子条件的曲线另有 $\sqrt6$ 的候选界，适用范围和外部依赖见[分项说明](results.md)。

**核验状态**　本稿以 AI 生成为主。作者说明，截至本版，尚无任何部分同时经人类核查并理解。数学论证需要独立审阅，Lean 只覆盖其中的局部命题和带前提的归约。样例耗时不能用于推算实际规模的性能。

## 怎样读这三个版本的费用

1. [最初中文稿](supplement/output/pdf/elliptic-discrete-logarithms.pdf)给出一般输入的 $3\sqrt2$ 候选常数。原稿保留，用于复查椭圆网、分支、壳权和小空间实现。
2. [联合窗口补充稿](supplement/output/pdf/elliptic-window-supplement.pdf)把多条仿射区间的处理改为共同外推与短区间递归。英文稿第 7 节采用这一路线。
3. [英文整合稿](paper.pdf)将一般求解与独立的判定、求值证明放在同一份文稿中。附录 A 自行推导所用的格高斯和算法。

令 $d\sim t\sqrt{n/\log_2 n}$，$\log_2 Y\sim\sqrt{n\log_2 n}/t$。一般求解的主项是

$$
2^{O(\sqrt n)}\left(Y^{12}+Y^6 n^{(1/2+o(1))d}\right).
$$

第一项包括重算。第二项的 $Y^6$ 来自原域插值的两个幂次与低层频率的四个幂次。取 $t=\sqrt{12}$ 时，$12/t$ 和 $6/t+t/2$ 同时等于 $\sqrt{12}$。如果其余费用不变，只压低第一项不会改进主常数。[路线图](supplement/roadmap/constants.md)中的 $\sqrt{10}$、$3$、$2\sqrt2$ 和 $\sqrt6$ 仍是一般求解的研究目标。

## 中文文稿索引

| 主题 | 页数 | 建议用途 |
| --- | ---: | --- |
| [椭圆曲线离散对数原稿](supplement/output/pdf/elliptic-discrete-logarithms.pdf) | 59 | 核对初版证明与原实现 |
| [多区间联合求和](supplement/output/pdf/elliptic-window-supplement.pdf) | 18 | 先读这里了解主常数的变化 |
| [循环核多项式、商同源与子群判定](supplement/output/pdf/elliptic-kernel-evaluation.pdf) | 25 | 与英文稿第 10 至 12 节对照，另含共同解判定 |
| [倍乘商的锥与壳权](supplement/output/pdf/elliptic-cones-and-shells.pdf) | 24 | 长下标、反射、三角数阶及限制 |
| [周期和与平移投影](supplement/output/pdf/elliptic-periodic-probes.pdf) | 22 | 未知阶、条件归约、三次相位 |
| [短自同态](supplement/output/pdf/elliptic-short-endomorphisms.pdf) | 24 | 小判别式与同源图上的特殊曲线 |
| [配对与短字符](supplement/output/pdf/elliptic-pairings-and-short-characters.pdf) | 15 | 小嵌入度与分块估计 |
| [群阶与短区间](supplement/output/pdf/elliptic-orders-and-short-intervals.pdf) | 35 | 逐域计数、分位数与条件结果 |
| [点表与子域](supplement/output/pdf/elliptic-tables-and-subfields.pdf) | 49 | 子域条件、例外集与随机化的区别 |
| [主常数与 Frobenius](supplement/output/pdf/elliptic-constants-and-frobenius.pdf) | 29 | 计费模型与关系构造 |
| [普通曲线上的配对与生成集](supplement/output/pdf/ordinary-pairings-and-generators.pdf) | 21 | 普通曲线的特殊构造 |
| [子集矩](supplement/output/pdf/elliptic-subset-moments.pdf) | 18 | 低阶矩与恢复的局限 |
| [Frobenius 图与超奇异曲线](supplement/output/pdf/frobenius-graphs-and-supersingular.pdf) | 18 | 辅助曲线与图上的插值 |
| [二元超奇异曲线的生成集](supplement/output/pdf/binary-supersingular-generators.pdf) | 8 | 生成集结论与乘法群算法依赖分开阅读 |

## 复核入口

在仓库根目录执行下列命令。第一个只需 Python 标准库，依次核对权重表、阶 53 的反例和 25 个剩余类。第二个需要 `pypdf`，还会验证 591 个归档文件的哈希和保存记录。第三个从源码包在空目录内独立生成 PDF。

```sh
make RESULT=ec-dlog examples
make RESULT=ec-dlog check-results
make RESULT=ec-dlog check-paper
```

原始 22 组和新增 95 组固定样例的完整重跑需要 SageMath、mpmath 等依赖。[Lean 导读](../../lean/ec-dlog/)列出两轮审计共用的 `Rate` 模块、104 个去重模块的范围及原有前提。[复现说明](../../scripts/ec-dlog/README.md)给出工具版本、准备依赖与三个独立的重跑入口。

[返回项目首页](README.md) · [固定样例与记录](../../experiments/ec-dlog/) · [历史版本索引](../../history.md)
