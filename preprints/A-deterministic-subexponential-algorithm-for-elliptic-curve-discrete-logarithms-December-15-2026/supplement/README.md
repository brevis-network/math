# 有限域椭圆曲线离散对数的确定性次指数算法

[中文研究稿](output/pdf/elliptic-discrete-logarithms.pdf)  ·  [七步证明导读](SHORT_PROOF.md)  ·  [推导笔记](notes/README.md)  ·  [Lean 入口](../../../lean/ec-dlog/formal/ECIdentity.lean)  ·  [形式验证记录](../../../experiments/ec-dlog/verification/lean.log)  ·  [固定样本记录](../../../experiments/ec-dlog/verification/samples.log)

**状态**　本文是 OpenAI Codex 根据所给研究问题和参考材料生成的研究稿，尚待独立同行复核。主定理及位复杂度论证写在正文和附录中。Lean 覆盖一系列局部定理，尚未把从曲线输入到最终位时间的整条证明形式化。样例均为小规模恒等式和误差检验，没有实际规模的端到端计时。

## 研究结论

输入为 $\mathbb F_q=\mathbb F_p[T]/(f)$ 的幂基表示、光滑长 Weierstrass 曲线及 $P,Q\in E(\mathbb F_q)$。目标为最小非负整数 $i$ 使 $[i]P=Q$，无解时返回 $\bot$。允许特征二和三、非循环群及复合阶基点。输入不必给出 $\operatorname{ord}(P)$、群阶分解或子群成员承诺。

令 $n=3+\lceil\log_2 q\rceil$，并记
$$
L_q[1/2,c]=\exp\big((c+o(1))\sqrt{\ln q\,\ln\ln q}\big).
$$

研究稿提出的确定性经典算法给出以下最坏情形上界。时间和空间须按同一行读取。

| 读法 | 位时间 | 工作位数 | 对应位置 |
| --- | --- | --- | --- |
| 仅验证目标量级 | $L_q[1/2,O(1)]$ | $n^{O(1)}$ | 定理 1.1、第 2 至 6 节及附录 A |
| 使用次指数空间 | $L_q[1/2,3\sqrt2]$ | $2^{O(\sqrt n)}$ | 定理 E.1、F.1 |
| 保持多项式空间 | $L_q[1/2,\sqrt{24}+\sqrt{80}]$ | $n^{O(1)}$ | 定理 G.1 |

证明不依赖 GRH、整数光滑性估计、随机分布假设或张量收缩猜想。两个显式主常数约为 $4.243$ 和 $13.843$。上界不确定实际运行的交叉点，尤其是附录 G 的分圆构造只保证在充分大的输入上进入渐近参数范围。

若另给正整数 $A\le\#E(\mathbb F_q)$ 且 $[A]P=O$，附录 H 将次指数项中的 $q$ 换为 $A$，另有 $n^{O(1)}$ 的乘法因子。给出 $A$ 的素因数分解时，按位降阶后可用其除二和特征以外的最大素因子。若无这样的素因子，全部步骤为多项式时间。

## 先核对哪些结论

1. **为什么能求和。** [带权公式](paper/support.tex) 在通用整环中约去网值，再在目标曲线上特化。解处的权无需相等。未知阶时用首次倍增控制到恰有一个解，已知阶后只查一周期内的前缀。避免了有限特征下非零贡献相消的问题。
2. **为什么只出现二次指数。** [网函数的分母与高度](paper/net.tex) 控制截断阶数。[共同 Tate 展开](paper/tate.tex) 把一个倍乘商变为四个三维整数盒之一。网下标对数字是仿射的，新增下标与它相乘后仍至多二次。第 4 节还用结点处的行列式独立检查高秩时的符号。
3. **为什么能精确返回。** [原域恢复与低空间重算](paper/arithmetic.tex) 先形成普通多项式代表，完成插值后才截断。只在小辅助素数上作乘法群指数枚举。复数 Fourier 反演的结果保证接近整数，用误差界唯一取整。
4. **为什么维数没有导致指数级枚举。** [附录 A](paper/quadratic.tex) 把每个 Gram 元素化为双线性高斯和，选择一个子和递归定相位，用两次 Poisson 求和控制枚举。$d\asymp\sqrt{n/\log n}$ 时，总成本上界是 $2^{O(d)}(nB)^{O(1)}n^{O(d)}$，其中 $\log_2 B=O(n/d)$。
5. **哪些论证只影响主常数。** [公共壳权与斜率分段](paper/residue.tex) 用到模形式的 Sturm 同余定理与尖点展开原理。[多项式空间改进](paper/poly.tex) 另用进位分离、分圆多项式和有向锥。省去两者仍可核对定理 1.1。

## 参考材料与方法来源

Kaiyi Zhang 的 [有限域乘法群参考稿 v2.2](https://github.com/kzoacn/math/tree/dlog-v2.2/preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026) 提供前缀统计、辅助素数、格高斯和、连续中心积分和面矩计算等思路。所给版本的 SHA-256 为 `13298a48c03a628fe42fb3ae8ddb554304a62f1865efcb0e27b019a8df0ce1ca`。另参考同目录的中文研究稿《不依赖光滑性的素数域离散对数算法》第 25 至 28 节。主稿列出 [Stange 的椭圆网](https://arxiv.org/pdf/0710.1316)、[Tate 曲线的坐标公式](https://www.ruhr-uni-bochum.de/imperia/md/images/mathematik/folder/lehrstuhlxiii/tmf07.pdf#page=32) 等引文及具体定位。

乘法群参考稿的结论不能直接给出一般曲线的时间界。本稿的椭圆网带权判别、共同退化、逐阶锥展开和各成本合并均须单独审读。

## 复现

所有命令从本目录执行。各检查均可在本地运行，不上传内容。

### 固定样例

环境为 Python 3.12.12、mpmath 1.3.0 和 SageMath 10.7。

```bash
bash checks/run_all.sh
```

[脚本入口](../../../experiments/ec-dlog/checks/run_all.sh) 顺序检查 22 组样例。完整记录见 [samples.log](../../../experiments/ec-dlog/verification/samples.log)。

- [两个固定网乘积](../../../experiments/ec-dlog/checks/witness_product.py) 比较 9,816 个整数系数位置。在 $\mathbb F_{43}$ 与 $\mathbb F_{49}$ 上，三个固定下标的权重依次为 $(0,0,42)$、$(0,0,4)$。各例采用四个形式分支和 18 个辅助素数。全阶插值使用预先截断的网因子，逐底数四盒插值只验证到三阶。
- [秩四网的独立计算](../../../experiments/ec-dlog/checks/rank_four.py) 同时检查高秩符号与可去零点。在 80 个分支上比较 1,840 个网值、1,600 个商至 $S^{12}$。模 53 和模 59 的两个例子有 $W_v(0)=0$ 而 $W_v'(0)\ne0$。另三个域有恒等于一的乘法参数积。
- [分量与成员判别](../../../experiments/ec-dlog/checks/components.py) 对八条小曲线上的 92 个非零 $p$ 扭点，从局部展开的核和两种直线乘积独立求出对数微分。两个非循环群中的 24 个子群外目标全部被基点阶消去，整周期权重和仍正确给出零。
- [标量和误差检验](../../../experiments/ec-dlog/checks/certified_scalar.py) 用 160 位球算术核对 192 个相位和的联合结果。包含混叠与舍入误差的区间 $19\pm0.0845$ 恰含一个整数。另检查极小对角元触发的提前返回。
- [分层插值](../../../experiments/ec-dlog/checks/sector_identity.py)、[逐点评价](../../../experiments/ec-dlog/checks/stream_projection.py) 和 [进位分离](../../../experiments/ec-dlog/checks/window_identity.py) 分别核对辅助幂底、有限留数及同值表示。这些样例包括故意选错参数的对照。

### Lean

[形式验证导读](../../../lean/ec-dlog/formal/README.md) 列出各模块的入口定理和主要假设。[完整声明审计](../../../lean/ec-dlog/formal/Audit.lean) 还会核对项目模块中的所有内核声明，包含私有辅助引理及自动生成的声明。

想检查主归约时，可先读 [奇数分量总归约](../../../lean/ec-dlog/formal/ECIdentity/RationalPrefix.lean) 的 `odd_component` 和 [跨特征的传递](../../../lean/ec-dlog/formal/ECIdentity/BaseReduction.lean) 的 `geometric`。前者在通用网、零点、变基及有理系数上的几何条件下推出搜索轨迹与前缀恢复。后者用同一个系数环把有理幂级数上的等式传到所有合格的辅助素数，在分母变成零时也保留正则商。仍需手写核对合流行列式与 theta 表达式的认同，以及达到数值精度的实际位代价。

[工具链](../../../lean/ec-dlog/formal/lean-toolchain) 为 `leanprover/lean4:v4.30.0-rc2`。[依赖文件](../../../lean/ec-dlog/formal/lakefile.toml) 固定 mathlib 提交 `5450b53e5ddc75d46418fabb605edbf36bd0beb6`。若需要第一次取得依赖，可执行

```bash
cd formal
lake update
lake exe cache get
bash check.sh
```

已有与该提交相符的 mathlib 及其同级依赖构建时，也可从本目录把包含 `mathlib/` 的父目录传给 `bash formal/check.sh`。脚本将本项目模块按依赖排序，在独立临时目录中从源码严格编译，并逐条核对 `#print axioms`。允许的三项为 `propext`、`Classical.choice`、`Quot.sound`。检查定理时应同时看其假设，特别是几何网、模形式、数值误差和成本模型的输入条件。

### 论文

使用 XeLaTeX 与 ctex、Noto Serif CJK SC、Noto Sans CJK SC、TeX Gyre Pagella、TeX Gyre Pagella Math、TeX Gyre Heros、DejaVu Sans Mono。Python 排版依赖为 ReportLab 4.5.1、pypdf 6.13.3。

```bash
python3 paper/build.py
```

[源稿](paper/main.tex) 依次载入各章节。构建时在 `tmp/pdfs/` 中检查交叉引用与排版，最终文档保存在 `output/pdf/`。

### 交付物的一致性

运行 `python3 verification/check_bundle.py` 可检查模块与日志清单、内部文档链接、公式和参考文献引用，以及 PDF 的页面跳转。该检查读取已有记录。重新执行数学检验使用前述 Sage 与 Lean 命令。

可在源稿目录运行 `sha256sum -c verification/SHA256SUMS` 核对交付时的文件内容。重新构建时，工具版本或日志格式的变化也可能改变文件摘要。
