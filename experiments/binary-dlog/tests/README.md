# 数值复核与实验范围

所有命令从项目根目录执行，保留 Python 断言。次数记作 $n$，辅助小域的大小记作 $q$。本目录包含固定参数的数学实验。它们与一般充分参数的复杂度证明分开。实验程序没有经过 Lean 验证。

## 1　最短的独立核验

```bash
python3 -BS tests/check_published.py
sage -python -B tests/check_examples_sage.py
```

第一条使用 Python 标准库和[素数证书](factor_certificates.py)，独立实现二元多项式乘除和快速幂。第二条可选，改用 SageMath 构造域并计算阶。都不调用求解程序。17 个固定答案涉及 $n=40,56,64,80,88,96,128,160,200,256$。其中 $80,88,96$ 在本套件中只提供最终答案的独立核验。

给定阶 $e$，验证 $g^e=1$ 以及对每个素因子 $p\mid e$ 都有 $g^{e/p}\ne1$，即可证明阶的最小性。有解时另验 $0\le j<e,\ g^j=h$。无解时另验 $h^e\ne1$。这些小型证书使用已知分解来缩短核查，统一算法无需输入大素数分解。

[标签转换测试](check_opaque.py)对 $1\le n\le6$ 的全部 5,214 个非零输入对，另行核对从纯域运算到幂基求解的转换，见[记录](logs/check-opaque.log)。[分块矩阵测试](check_detshort.py)使用合成整数及有理多项式矩阵检查[确定性时间补充](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/research/detshort.md)的关键等式，见[记录](logs/check-detshort.log)。两项测试均可用 `python3 -BS` 从根目录运行。

## 2　从小网格到完整有限实验

推荐 Python 3.10+ 和 Linux 或 WSL。下表标出主要额外依赖。除特别说明外，命令不会改写存档。想核对 Python 方程实现可先运行[参考实现的回归测试](../reference/README.md)。

| 目的 | 命令 | 额外依赖 |
|---|---|---|
| $n=21$，重建两个圆系统 | `python3 -B tests/grid_hermite_d3.py` | NumPy、g++ |
| $n=21$，使用该系统的已存输出 | `python3 -BS tests/two_example.py` | g++ |
| $n=40$，一套完整网格 | `python3 -B tests/binary40.py` | NumPy、g++ |
| $n=40$，使用保存的网格结果 | `python3 -BS tests/binary40.py --reuse-grid` | 标准库 |
| $n=40,56,64$，小型传输矩阵 | `python3 -BS tests/minitransfer.py` | 标准库 |
| $n=40,56,64$，固定 $q=256$ 的传输矩阵 | `python3 -B tests/transfer256.py` | NumPy、g++ |
| $n=128,256$，传输矩阵和配对样本 | 见下一节 | g++、Boost 等 |
| $n=160,200$，固定 $q=32$ 的传输矩阵和补充关系 | `python3 -BS tests/binary160.py` 和 `python3 -BS tests/binary200.py` | 标准库 |

几个需要区分的结果如下。

* [21 次实验](two_example.md)取 $q=128,d=3,L=7^2\cdot337$，每个网格核验 1,264,716 条平面方程。16 个元素组成 256 对输入，213 对有解、43 对无解。`python3 -BS tests/two_example.py --all-orbits --jobs 5` 另按 Frobenius 轨道检查整个指数范围，包含全部 699,135 个轨道代表。详见[结果](two_example_results.json)。
* [40 次实验](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/finite40.tex)取 $q=256,d=5,L=61681$。`--both-grids` 可与两套网格的结果比较。给 `--reuse-grid` 另加 `--all-large --jobs 5` 会检查全部 61,681 个投影指数类和隐藏乘子，运行可能需要数小时。[完整记录](binary40_all.json)可供比对。相同定义多项式在统一算法的保守参数下走 $L=1$ 的分支。
* [小型传输矩阵](minitransfer.md)、[56 次译码](decoder56.md)、[64 次译码](decoder64.md)、[160 次构造](binary160.md)和[200 次构造](binary200.md)各有单独说明。`transfer256.py` 文件名中的 256 是辅助域大小。它与 `binary256.py` 对应的输入次数不同。前者带 `--reuse` 时不重算传输矩阵。

## 3　128 次和 256 次的配对计算

```bash
python3 -BS tests/binary128.py --reuse
python3 -BS tests/binary256.py --reuse
OPENBLAS_NUM_THREADS=5 OMP_NUM_THREADS=5 python3 -B tests/binary128.py
OPENBLAS_NUM_THREADS=5 OMP_NUM_THREADS=5 python3 -B tests/binary256.py --jobs 5
```

前两条读取保存的核向量，重新生成并检查全部行与全部标签，然后做配对插值。不复算秩。后两条从曲线参数开始构造矩阵并消元，最后与存档逐项比较。最后一条同时构造 128 次的子域实例。需要支持 C++17、128 位无符号整数的 g++ 和所用的 Boost 头文件。新建矩阵还需要 NumPy，256 次的矩阵消元需要 OpenMP。默认使用 `-march=native`，可用 `--portable` 关闭。默认检查不会覆盖存档。`--save` 选项会更新存档。

| 结果 | 128 次 | 256 次 |
|---|---:|---:|
| 定义多项式 | $T^{128}+T^7+T^2+T+1$ | $T^{256}+T^{10}+T^5+T^2+1$ |
| 消元矩阵行数 | 8,676 | 8,760 |
| 列数 | 8,301 | 8,361 |
| 单位主元 | 8,300 | 8,360 |
| 逐项复验的完整行数 | 65,537 | 65,537 |
| 逐项复验的配对标签 | 34,848 | 36,608 |
| 十个元素的全部有序对 | 59 有解，41 无解 | 49 有解，51 无解 |

[128 次记录](binary128.json)和[256 次记录](binary256.json)保存曲线、嵌入、列向量、校验摘要及输出。标签表由程序重新生成。[论文的配对章节](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/paired.tex)证明给定这些表后，插值能覆盖两个固定域中的全部指数。选择的十个元素只用于回归测试。进一步细节见[128 次插值](paired128.md)、[256 次插值](paired256.md)和[合数模消元](panel256.md)。

在本次 Linux x86-64 环境中，重算最后一条命令耗时约 160 秒，单个进程的最大常驻内存约 1.77 GiB。临时文件也需数 GiB 空闲空间。机器指令集、BLAS、线程数和并发负载均影响耗时。

## 4　单独测插值引理

```bash
build="$(mktemp -d)"
for d in 2 4 8; do
    g++ -std=c++17 -O3 -march=native -DCHECK_MINIMUM "-DEXAMPLE$d" \
        notes/verify_two_polynomial.cpp -o "$build/two$d"
    "$build/two$d"
done
```

这个程序按充分参数生成具有指定指数和公共非零乘子的表。在不把指数传给插值过程的情况下，检查重建指数并复验数据。程序默认使用 $d=2$，通过编译选项另测 $d=4$ 和 $d=8$。`-DCHECK_MINIMUM` 还会把最小次数解与所有基向量上的最小重数逐项比较。这里没有用圆方程求取真对数表。

## 5　独立检查带符号和与逐位求解

```bash
python3 -BS tests/check_coded.py
python3 -BS tests/check_folding.py
python3 -BS tests/check_stream.py
```

三条命令只需要 Python 3.10 以上版本的标准库。它们测试[快速随机算法](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/build/folding.tex)中的数学步骤。

* [编码与求和](logs/coded.log)检查小域方程的全部 64 个赋值、八种零坐标情形、频率收缩、转置和形式逆截断。截断少一次的反例会把应为 1 的结果变成模 64 的 49。
* [随机投影](logs/folding.log)在特征 3、5、101 上核对 1,620 组联合像维数分解，以及 8,192 项合成符号和及其转置。另有编码、进位和带边界的范数方程测试。
* [两遍逐位求解](logs/stream.log)比较 240 组 Toeplitz 最低权项和 640 组有理数重构。测试故意加入只取一个子集的情形，记录了未恢复完整公分母的情况。正式算法使用更多独立子集并在输出前验表。

这些是小规模代数自验。它们没有实现一般参数的整套随机算法，也没有实测渐近多带位复杂度。


## 6　自适应制表与奇异网格

一般参数的证明和目前的边界见[中文复核](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/research/adaptive.md)。在工程根目录运行 `python3 -BS checks/replay_adaptive.py`，可逐项重新计算标准库支持的 11 个测试，对照保存的输出，并核对七个补充 Lean 文件与重放记录中的摘要。加上 `--singular` 再运行第 12 项，需安装 NumPy 和 python-flint。重新编译 Lean 引理并做内核检查请另运行 `bash extra/deterministic.sh`。

也可按下列命令分别运行。除最后一条外只需 Python 3.10 以上的标准库。

```bash
python3 -BS -Werror tests/check_budget.py
python3 -BS -Werror tests/check_diagonal.py
python3 -BS -Werror tests/check_dual.py
python3 -BS -Werror tests/check_blocks.py
python3 -BS -Werror tests/check_panels.py
python3 -BS -Werror tests/check_condense.py
python3 -BS -Werror tests/check_projector.py
python3 -BS -Werror tests/check_mixed.py
python3 -BS -Werror tests/check_merges.py
python3 -BS -Werror tests/check_adaptive.py
python3 -BS -Werror tests/check_stationary.py
python3 -B -Werror tests/check_singular.py
```

| 复核对象 | 样本及检查内容 |
|---|---|
| [位复杂度](logs/check-budget.log) | 有理数精确代入，夹住 $9.66176363480333741056\ldots$。检查三种节省空间的调度、532 棵二叉树和 65,535 次前缀扩展 |
| [对角平移](logs/check-diagonal.log) | 40,400 个标量，57,892 个二阶矩阵，216 组交错矩阵，含复合模数的混合选择 |
| [共同对偶方阵](logs/check-dual.log) | $q=8,16$ 共 21 张网格，逐项核对 1,352,709 个整数条目。只在 $q=16$ 时检查字符向量 |
| [块 Toeplitz 求解](logs/check-blocks.log) | 2,220 个可直接消元的系统含 560 个奇异系统。另有 2,811 个非单位主元情形，从对应素域重算。还检验了 72 组交错矩阵和 180 次初始求核 |
| [分批求像](logs/check-panels.log) | 2,439 个列块、56,917 个条目全部与完整矩阵一致。覆盖 405 个不满宽度的尾块，另有 79 个非单位主元情形在相应素域重验 |
| [双侧折叠求值](logs/check-condense.log) | 103 组系统、3,252 个窗口、1,978 次辅助乘积，含 24 组幂零元测试。一组例子中全部窗口的秩都小于 12，经过宽 11 和宽 1 的两步提取恢复了 12 维像 |
| [两次压缩求核](logs/check-projector.log) | 90 组输入、979 组求值、2,908 个窗口。分组重建 133,076 个条目，23 个分支均需两次非零提取。用普通消元检查核基 |
| [混合平面乘法](logs/check-mixed.log) | $q=8$，13 个平面含重复项，核对提升环中 819 个关联值。另用 13 个辅助素数、1,443 次特化核对三段算法及其转置共 152 个输出 |
| [区间合并](logs/check-merges.log) | 28 组不同分段共 7,168 个试点。16 组含亏秩子段，8 组在所有试点都奇异。核对 134 对移位逆矩阵的三角极限，用仿射递推与预解式分别求出 660 个矩阵系数 |
| [选行与验幂](logs/check-adaptive.log) | 96 组合成系统产生 168 个终端分支。$q=16$ 的 6 组曲线各试 3 种批宽，33 张分支表都通过实际扩域验幂，并与完整消元给出的相对表相差一个单位 |
| [奇异校正和对偶行](logs/check-stationary.log) | 216 组合成系统，含非自由核、不能提升的方向和错误锚点。5 个小型椭圆例子与完整圆方程比较 |
| [真实的一维核](logs/check-singular.log) | 需要 NumPy 和 python-flint。$q=64$ 模 331 的 331 个原像校正后读数均为 112，另一个独立求解给出 133。单行法用 2 个非零系数读出 17 个比例。模 151 的实例中锚点不成立 |

[自适应程序](../reference/adaptive.py)使用显式列，遇到分裂可以重新开始选行。它实现了候选表的群检验、三张网格内查找残差、删除相关投影行、成批更新和小投影求解。测试使用普通矩阵运算。紧凑逆的各个恒等式另行检查。不能从这些运行时间推出一般位时间指数。

其余复核包括[两种取坐标方法](check_flags.py)和[本轮回归记录](logs/recheck.log)。前者在每个次数 1 至 10 的两个基中遍历全部坐标词，共 4,092 组。
