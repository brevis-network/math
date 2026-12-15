# 单带时间常数 √12 的复核材料

配套英文稿为 *Elliptic Curve Discrete Logarithms in L[1/2] Time*。本包核查定理 1.2 的局部性和计时推导，并提供七组有限计算。原稿的球面求和算法、具体单带实现与各阶段的费用上界仍由数学论证给出。完整的 Lean 存在性定理及其导出证明另见 [ec-dlog-lean-v1](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1)。

## 1. 两个 Lean 文件各自证明了什么

[LocalTape.lean](LocalTape.lean) 直接迭代 Mathlib 的 `TM0.step`。初始头位置为零，`position` 是记录轨迹的数学函数。它不会改变读写头的操作。

- `LocalTape.local_prefix` 比较两条初始带。假设它们在窗口内相同，且原运行每次执行指令时都在窗口内，则对应的状态、指令、头位置和窗口内内容相同。各自的窗口外内容保持不变。
- `LocalTape.local_halt` 比较停机判定。这需要最后一步之后的头位置也在窗口内，因为停机仍要读取该位置的符号。
- `LocalTape.left_return` 允许替换严格右半带。`LocalTape.buffer_return` 允许同时替换 $[-w,0]$ 的两侧，含 $w=0$。在原运行限于指定区域并返回原点的前提下，两者都保持运行长度和局部结果。引理 10.4 中具体程序为何满足地址限制，要读正文的扫描构造。

[RateSqrtTwelve.lean](RateSqrtTwelve.lean) 引用公开版本的 `ECIdentity.Rate`。独立压缩包附有该模块的原始副本。以下定理位于 `SqrtTwelveRate` 命名空间。

| 入口 | 结论与假设 |
| --- | --- |
| `dimension`、`grouped_limit` | 按式 (4.1) 逐次取整，$\log_2Y/X_n\to1/\sqrt{12}$ |
| `access` | $Y^8Y^2+Y^2(Y^4n^{d/2})=Y^{10}+Y^6n^{d/2}$ |
| `Schedule.total_le` | 以式 (10.3) 的扫描费用和式 (10.4) 的五项规模上界为前提，连同常数开销和加一项推出式 (10.5)。短记录的多项式因子已经计入 $H=2^{C\sqrt n}$。取 $C\ge4$，证明中的统一外因子可取 $H^5$ |
| `exact_clock` | 若充分大时上述 `Schedule` 成立，整数时钟 $t(q)=\max\{T_q,\lceil\exp(\sqrt{12}\sqrt{\ln q\ln\ln q})\rceil\}$ 对所有 $q$ 覆盖所给时间。其归一化对数趋于 $\sqrt{12}$，且对任意正 $\varepsilon$ 成立最终上界。小参数使用 Lean 的全定义实函数约定 |
| `Charges.total_le`、`from_count` | 另一种入口。给出外围操作和节点调用的两份步数列表，假设条数和逐条上界成立，推出总步数和逐 $\varepsilon$ 的上界 |
| `field_limit`、`optimum`、`below_four` | 核对自然对数换算、本文上界表达式的最小值，以及 $\sqrt{12}<4$ |

`exact_clock` 证明的是给定费用前提下的时间结论。两个文件都没有构造定理 1.2 的完整机器，未导出 `ECSolve.Specification.SearchAt (Real.sqrt 12)`。

## 2. 复编 Lean 和重放

使用 Lean 4.30.0-rc2，Mathlib 修订为 `5450b53e5ddc75d46418fabb605edbf36bd0beb6`。命令参数为已有的依赖包目录，包含编译好的 `mathlib` 和同级依赖。在解压后的 `sqrt12-checks` 目录运行。

~~~sh
sha256sum --check SHA256SUMS
python3 -IBS check_rate.py /path/to/.lake/packages --fresh
~~~

脚本在临时目录校验 `Rate.lean` 的源文件哈希，以 `-DwarningAsError=true` 编译，检查指定的 17 项 `#print axioms` 输出并逐模块重放。`--fresh` 生成一个只导入两个附件的模块 `BothChecks`，用 `leanchecker` 从空环境重放它及全部传递依赖。缺少 Git 元数据时需另行核对 Mathlib 版本。

[本次运行记录](lean-verification.txt) 包含工具版本、源文件哈希、各入口的公理和重放结果。17 个入口只使用 `propext`、`Classical.choice` 和 `Quot.sound`。完整机器的历史核验范围见 [v1 公开材料](https://github.com/kzoacn/math/tree/ec-dlog-lean-v1/lean/ec-dlog-lean)。

## 3. 与公开版规格对照，可选

[AgainstV1.lean](AgainstV1.lean) 直接导入 [v1 的 Specification.lean](https://github.com/kzoacn/math/blob/ec-dlog-lean-v1/lean/ec-dlog-lean/certified/ECSolve/Specification.lean)。不运行这项检查也能独立复编以上两个附件。

- `SqrtTwelveInterface.rate_at_v1` 在同一个 `Schedule` 假设下，用 `exact_clock` 直接得到公开定义 `ECSolve.Specification.rate`，同时保留时钟对全部参数的覆盖。
- `SqrtTwelveInterface.halts_at_v1` 用 `Iff.rfl` 核对局部性文件中的 `run` 和最后一次停机测试，与公开版 `halts` 的步数约定完全一致。此处没有证明具体求解器会停机。

在 [v1 项目](https://github.com/kzoacn/math/tree/ec-dlog-lean-v1/lean/ec-dlog-lean) 中按说明使用 `certified/check.py` 的 `--build-dir` 生成对象目录。它应同时包含 `ECSolve/Specification.lean`、对应的 `.olean` 及其传递依赖。回到本复核包执行以下命令。

~~~sh
python3 -IBS check_rate.py /path/to/.lake/packages --v1-objects /path/to/objects --fresh
~~~

脚本额外检查公开规格的源文件哈希、19 个入口的公理和三份文件的重放。[本次对照记录](v1-interface.txt) 中包含基础的 17 个入口和额外两项对照。请使用从公开版重建的对象目录。单个源文件哈希无法保证任意现成对象的来源。

还可以用 `--audit-all` 校验指定入口以外的声明。以下命令逐一调用 `Lean.collectAxioms`，遇到新设公理或非标准依赖时立即失败。省略 `--v1-objects` 可对两个独立附件和复用的 `ECIdentity.Rate` 做同样的检查。

~~~sh
python3 -IBS check_rate.py /path/to/.lake/packages --v1-objects /path/to/objects --audit-all
~~~

[逐模块审计记录](declarations.txt) 中，本次新增文件共有 176 项内核声明，包括生成的声明和私有引理。公开版原有的 `ECIdentity.Rate` 另有 211 项。这个计数不包括 Mathlib 及公开版的其他依赖。定理条目数也不等同于数学上相互独立的结论数。

| 文件 | 内核声明 | 定理条目 |
| --- | ---: | ---: |
| `LocalTape.lean` | 101 | 68 |
| `RateSqrtTwelve.lean` | 73 | 46 |
| `AgainstV1.lean` | 2 | 2 |
| `ECIdentity/Rate.lean`，复用 | 211 | 175 |

## 4. 七组有限计算

前六组使用 Python 3.10 及以上标准库。第七组额外需要 mpmath 1.3.0。请保留 Python 断言。以下命令也可用来逐字比较 [本次输出](../../experiments/ec-dlog-sqrt12/finite-tests.txt)。

~~~sh
set -eu
for name in net spheres tate cones lift locality gaussian
do
  printf '\ncheck_%s.py\n' "$name"
  if [ "$name" = gaussian ]
  then
    python3 -IB check_gaussian.py
  else
    python3 -IBS "check_$name.py"
  fi
done > repeated.txt
cmp finite-tests.txt repeated.txt
~~~

| 文件 | 覆盖的算例 |
| --- | --- |
| [check_net.py](../../experiments/ec-dlog-sqrt12/check_net.py) | 重算 $\mathbf F_{13}$ 表。固定种子对照 2,520 组点运算、合流行列式、奇商和 Ward 恒等式 |
| [check_spheres.py](../../experiments/ec-dlog-sqrt12/check_spheres.py) | 枚举六组整数球，检查 586 个平衡表示和 1,758 个目标余数的隔离 |
| [check_tate.py](../../experiments/ec-dlog-sqrt12/check_tate.py) | 在六个域上做 900 项模 $t^8$ 的商式比较，含特征二、三和退化角标 |
| [check_cones.py](../../experiments/ec-dlog-sqrt12/check_cones.py) | 逐阶 Laurent 除法对照有符号锥式，另验斜率端点、首切片反射和奇偶代换。额外边界测试包含偶数参数 |
| [check_lift.py](../../experiments/ec-dlog-sqrt12/check_lift.py) | 在 243 元域上以模 9 和模 27 的一致提升重构低阶系数，检查保留节点，再故意引入提前整除和不一致提升 |
| [check_locality.py](../../experiments/ec-dlog-sqrt12/check_locality.py) | 在 $(\mathbf Z/9)[u]/(u^2+1)$ 上以独立进程只接收节点值和约束。通过辅助素数、插值和带符号 CRT 求值，与直接计算比较 |
| [check_gaussian.py](../../experiments/ec-dlog-sqrt12/check_gaussian.py) | 用 155 位十进制精度对照半格递推、并列最近点的相消、共轭 Gram 矩阵的 Poisson 变换、倒数恒等式和两个同时阻尼的筛选条件 |

节点测试令 $V(t)=1+wt$，依次取 $w=2,u$，并将环中全部 72 个单位分别代入。截断次数 2 和 218 产生相同的移交数据，因为新增 216 项可分成九个取值相同的 24 项块。144 次比较全部一致，含 2 次零值与 16 次非零非单位值。其余 126 次若改用点值的逆元，则有 124 次得到错误答案。该测试直接枚举很小的辅助相位和，目的是单独复核节点代数与数据传递，不测量渐近运行时间。

本包供本地复核。Hexagon 投稿源码 ZIP 只装入英文稿的 pdfLaTeX 源文件。
