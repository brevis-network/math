# Python 参考实现

本目录供阅读、复核公式和运行小例。使用 Python 3.10 或更新版本（标准库），从项目根目录运行。不要用 `-O` 关闭断言。Python 对多项式用整数编码，整数第 $i$ 位是 $T^i$ 的系数。`0x13` 表示 $T^4+T+1$，`2` 表示 $T$，`11` 表示 $T^3+T+1$。Lean 的命令行用从左到右低位在先的字符串，两者含义相同。

```bash
python3 -BS -m reference solve 0x13 2 11
python3 -BS -m reference solve 0x13 8 2
python3 -BS -m reference size 31
python3 -BS -m reference solve 0x10000000039 2 3
```

| 输入 | 输出或用途 |
|---|---|
| `0x13 2 11` | 阶 15，指数 7，复算得 11 |
| `0x13 8 2` | 阶 5，目标不在底数生成的子群中，目标的五次幂为 6 |
| `size 31` | 只给参数与矩阵维数，区分 Lean 中显式投影的布局和 Python 消去纤维后的布局 |
| `0x10000000039 2 3` | 阶 1099511627775，指数 5290992207。标准参数下所有素因子都属于小分支 |

用 `solve` 时，目标不在子群中对应有效结果 `exponent: null`。零元素和可约模数属于输入错误。`Result.check_powers` 检查幂等式、答案的范围或无解见证。阶的最小性来自分量计算，也可以像[独立证书](../tests/check_published.py)那样另行证明。

## 先查看规模

当 `size` 返回 $L>1$，标准算法会用一张非常大的关系矩阵。此时命令行默认报告维数并退出。只有显式给出 `--build-table` 才进入完整构造。Python 函数 `discrete_log` 和 Lean 求值入口没有这个命令行保护。以 $n=31$ 为例，即使做过符号识别和纤维代换，Python 仍需处理 8,796,090,932,078 列。请先看 `parameters(n)`。想实际核对大分支的方程，可使用[缩参实验](../tests/README.md)。

## 与论文的对应

| 文件 | 作用 |
|---|---|
| [opaque.py](opaque.py) | 以相等、加法、乘法三种操作从抽象域元素取得系数，见[独立证明](../../../lean/binary-dlog/oracle/README.md) |
| [binary.py](binary.py) | 二元多项式基、扩域塔、迹、求根和公共嵌入 |
| [curves.py](curves.py) | 普通椭圆曲线、平移、商曲线与标记原像 |
| [sections.py](sections.py) | 平面截面和圆的全部根，包括重根和无穷远 |
| [circles.py](circles.py) | 纤维替换、单个扭曲陪集上的方程与投影 |
| [kernel.py](kernel.py) | 合数环核的列变换、单位理想和有序列消元 |
| [interpolate.py](interpolate.py) | 带未知公共非零乘子的两轮插值 |
| [solve.py](solve.py) | 充分参数、制表、两次求坐标、小素数幂和最小指数 |
| [transfer.py](transfer.py) · [action.py](action.py) | 平移矩阵和利用加法群变换的圆作用 |
| [columns.py](columns.py) · [compressed.py](compressed.py) | 两阶段消元、分支处理和丢失幂次的逐位恢复 |
| [adaptive.py](adaptive.py) | 以实际扩域幂检验候选表，用至多三张网格找证据，演示选列、成批消元和低秩收尾 |
| [stationary.py](stationary.py) | [奇异网格](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/stationary.tex)上的核方向校正、单行对偶求解及全配对方程 |
| [packed.py](packed.py) · [filtered.py](filtered.py) | 部分缩参实验使用的并排域运算和次数筛选 |

```python
from reference.solve import discrete_log, parameters

cfg = parameters(4)
assert cfg.L == 1
answer = discrete_log(0x13, 2, 11)
assert (answer.order, answer.exponent) == (15, 7)
```

为了便于核对，部分程序采用普通行列运算。这里没有实现快速张量秩算法、单带编译器或全部节省空间的变体。机器证明针对 [Lean 工程](../../../lean/binary-dlog/formal/README.md)。本目录的实现另做数值检验。

## 回归测试

```bash
python3 -BS -m reference.check --extended
python3 -BS tests/check_action.py
python3 -BS tests/check_columns.py
python3 -BS tests/check_transfer.py
python3 -BS tests/check_packed.py
python3 -BS tests/check_compressed.py --extended
python3 -BS tests/check_stationary.py
python3 -BS tests/check_adaptive.py
```

第一条覆盖次数 1 到 6 的选定标准域中全部 5,214 对非零输入、合数模下 576 个行前缀的核、多个小曲线网格和塔域中的 21 次例子。完整记录见 [checks.json](checks.json)。若要逐字节比较，可给第一条追加 `--save /tmp/example-check.json`，然后用 `cmp reference/checks.json /tmp/example-check.json` 检查。其余测试覆盖圆算子、模数分支、平移矩阵、并排域运算和恢复缺失的素数幂。
