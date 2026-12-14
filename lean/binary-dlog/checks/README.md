# 单带定理的独立核验

下文的项目根目录为独立压缩包内的 `binary-logarithms/`。若使用 `kzoacn/math` 的完整检出，可从仓库根目录执行 `make RESULT=binary-dlog check-lean`。同一项目的 [GitHub 发布页](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.2) 提供源文件和三种导出的选择。

建议先读 [PublicStatement.lean](../formal/BinaryPT/PublicStatement.lean)，再决定是否接受它表达的数学命题。该文件只导入 Mathlib，依次给出多项式编码、有效输入、答案、整带结果与确定性单带步数界。[Solve.lean](../formal/BinaryPT/Solve.lean) 最后证明的就是这个命题。下面所有内核都检查这个入口。更快算法的具体时间指数以及实验程序另行分析。

附有[仅依赖 Lean 基础库的题目](../bare/README.md)，把题目中的多项式改写成逐位异或卷积，把纸带写成所有整数上的函数，并保留绝对头位置。两个版本之间的转换严格保留步数。该版导出使用 `DLP_STATEMENT=BitDLP` 和 `output/bitproof/`。本页默认检查原版。

## 1. 不使用工程对象文件的检查

[压缩证明目录](../output/proof/) 包含 `statement.ndjson.zst` 和 `solve.ndjson.zst`，均为 Zstandard 压缩的 [Lean 导出格式](https://lean-lang.org/doc/reference/latest/External-Kernels/)。前者仅导入独立题目文件并导出命题，后者从证明入口导出定理。只需下载这两个压缩文件及 `archives.sha256`，保存到同一目录。源代码包中另附 `checks/` 的脚本、配置和记录。

在项目根目录运行。需要 Bash、Python 3、GNU sha256sum、zstd，临时目录约需 700 MiB 可用空间。第一条命令只做哈希、逐字节对照和结构检查。第二条增加 Nanoda 的完整类型检查。若外部检查器安装在其他位置，修改命令中的可执行文件目录即可。

```bash
bash checks/external.sh output/proof compare
checkers="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
PATH="$checkers:$PATH" bash checks/external.sh output/proof nanoda
PATH="$checkers:$PATH" bash checks/external.sh output/proof con-ron con-leche leanchecker leanchecker-paranoid
```

如需同时调用与原项目匹配的 `lean4lean`，额外设置下文的 `LEAN4LEAN_433`，并把 `lean4lean` 作为最后一个参数。把多种检查器名称合写在同一行可共享解压和对照。示例只在检查导出时临时设置路径，重建 Lean 工程时请使用项目锁定的 4.33.1 版本。各工具的安装信息见 [Lean 的外部内核文档](https://lean-lang.org/doc/reference/latest/External-Kernels/)。

**实际核验结果。** 完整导出的 SHA-256 为 `c8c4166ae25c535ee436eb9bff526451bf0cab15ea0e5ba2e0a910b4d081a9bf`，非压缩大小 696,379,908 字节。独立命题 26,989,268 字节全部逐字节等于完整导出的开头。最后一个声明为 `BinaryDLP.polynomial_time`，其类型表达式为常量 `BinaryDLP.PolynomialTime`，不带任何参数。没有额外的假设。`verify_export.py` 检查名称、类型引用和公理清单，不承担类型推导。对这个导出文件允许的公理严格限于 `propext`、`Classical.choice` 和 `Quot.sound`。

| 工具及模式 | 本次结果 | 记录 |
|---|---|---|
| Nanoda 0.4.17，三公理白名单 | 79,692 个声明，零错误 | [日志](logs/nanoda.log) |
| con-ron，`--verified` | 接受 | [日志](logs/con-ron.log) |
| con-leche，`--verified` | 接受 | [日志](logs/con-leche.log) |
| Lean 4.36.0 默认内核，`--from-export` | 接受 | [日志](logs/leanchecker.log) |
| Lean 4.36.0 paranoid，`--from-export` | 接受 | [日志](logs/leanchecker-paranoid.log) |
| 匹配 4.33 系列的 lean4lean，`--import` | 接受 | [日志](logs/lean4lean-aligned.log) |

六种配置有共同的理论和实现来源，不能视作六份相互独立的人工作证。例如两个 C++ 内核使用相同的实现基础。**版本差异**会影响个别检查工具。随 Lean 4.36.0 提供的 `lean4lean` 读取这个 4.33.1 导出时在 `Nat.mod` 报缺少 `Decidable.intro`，见[原始记录](logs/lean4lean-4.36-incompatible.log)。使用下文匹配版本后，同一文件检查通过，没有为适配检查器修改证明。

[声明计数](logs/compare.log)因口径而异。显式导出将同一归纳块的类型、构造子、递归原理一起导出，还有字面量所需的声明。按名称计得 79,692 个，其中 59,967 个定理。把归纳块视为单条记录并合并商类型包的方式会得到较小计数。直接在 Lean 环境中从定理沿可见类型及定义体追踪，则有 78,750 个可达名称。九个项目库的全量模块条目又是另一项统计，包含该定理从未引用的旧方案和编译器生成的辅助定义。

## 2. 从 Lean 源程序重新生成导出

项目锁定的编译器为 Lean 4.33.1，依赖固定在 [lake-manifest.json](../formal/lake-manifest.json)。以下命令假设以 Elan 调度 `lake`，开发工具在一个临时目录内构建。对一般使用，Mathlib 缓存可以节省构建时间。如从无项目构建产物的目录开始，`lake --no-cache build BinaryPT.Solve` 可以从源码编译所需的 Mathlib 模块和工程模块。

```bash
(cd formal && lake --no-cache build BinaryPT.Solve)
audit_dir="$(mktemp -d)"
git clone --quiet --branch v4.33.0 --depth 1 https://github.com/leanprover/lean4export.git "$audit_dir/exporter"
(cd "$audit_dir/exporter" && test "$(git rev-parse HEAD)" = 15f6055e299ad5b89345e533cc2192f4cc00f659 &&
    ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build)
bash checks/export.sh "$audit_dir/exporter/.lake/build/bin/lean4export" "$audit_dir/out"
git clone --quiet https://github.com/digama0/lean4lean.git "$audit_dir/lean4lean-src"
(cd "$audit_dir/lean4lean-src" && git checkout --quiet f38a4509971938efcad3474120b64c9b54dcde88 &&
    ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4lean)
export LEAN4LEAN_433="$audit_dir/lean4lean-src/.lake/build/bin/lean4lean"
bash checks/external.sh "$audit_dir/out" lean4lean
```

[工具哈希](logs/tools.txt)记录本次 Linux x86-64 环境所用文件。构建路径等可能改变工具本身的哈希，导出文件另有[独立摘要](exports.sha256)。`checks/export.sh` 也可以配合已构建的 [lean4export](https://github.com/leanprover/lean4export) 使用。

### 无缓存重建的差异

另在一个临时目录中取[九个依赖的指定版本](logs/clean-sources.log)的 Git 源码，移除对项目和依赖的已有构建产物的依赖。在 Lean 4.33.1 工具链下从头执行 `lake --no-cache build BinaryPT.Solve`，[4,163 个构建任务](logs/clean-build.log)全部成功。此处工具链本身及随附的 Lean 标准库直接来自发行版。随后[构建九库并复核总表和输入语义](logs/clean-all.log)，再用 [Lean 4.33.1 从空环境重放最终入口](logs/replay-clean.log)，退出状态为 0。

重新导出的独立命题与归档命题逐字节相同。重新导出的证明长度也相同，SHA-256 为 `ee1cdfb11a1f9223c724a36750d2002017b14ca6721bde391d2d3f6adde3f267`。[逐记录比较](logs/compare-builds.log)找到三处单字节差异，均为 Mathlib 中 `FaaDiBruno` 模块的自动局部名称后缀。名字编号 477963、477969、477983 只用作 `forallE` 或 `lam` 中绑定变量的显示名，合计六处。Lean 的绑定变量按下标引用。没有改动常数名、类型引用或证明中的变量下标。

压缩包只保存第一次的导出。用下面命令可对自己的重建作逐记录比较。需要约 700 MiB 额外空间保留解压的第一次证明。

```bash
zstd -qdc output/proof/solve.ndjson.zst >"$audit_dir/original.ndjson"
python3 -BS checks/compare_builds.py "$audit_dir/original.ndjson" "$audit_dir/out/solve.ndjson"
```

`identify.sh` 要求导出文件对整体符合[首次摘要](exports.sha256)或[重建摘要](clean-exports.sha256)。新的构建环境仍可能产生其他差异。如果不符合，`export.sh` 会停止，保留产生的文件供检查。上面的比较脚本只辨认这一类局部名称差异，其他变化需要单独核对。即使名称比较通过，也应重新用内核检查原始数据。对本次重建，我还用上述六种配置[直接检查了第二份证明](logs/clean-external.log)，均通过。

## 3. 规格与数学语义

以下命令从 `formal/` 执行。先完成 `lake build`，以便检查额外的椭圆曲线推论。

```bash
cd formal
lake env bash ../checks/check.sh
lake env bash ../checks/abstract.sh
lake env lean -DwarningAsError=true ../checks/Ordinary.lean
```

* [Standalone.lean](Standalone.lean) 只导入独立题目。它证明分块和输出唯一、数字可唯一解析、带编码单射，以及停机步数与 `TM0.eval` 的关系。
* [Coverage.lean](Coverage.lean) 仅再用 Mathlib。它证明每个正次数都有合法输入，任意合法模下的非零元素对均可表示，答案确实给出乘法阶、最小指数或无解证书。
* [Apply.lean](Apply.lean) 把以上语义定理接到公开入口。[Reachable.lean](Reachable.lean) 检查实际定理类型和递归声明依赖。见[实测记录](check.txt)。
* [AbstractField.lean](AbstractField.lean) 和 [AbstractApply.lean](AbstractApply.lean) 把主命题转到任意抽象特征二有限域。域、定义多项式及整域坐标映射先于元素对固定。一台机器在每个域上给出阶及最小指数或排除所有解。见[实测记录](abstract.txt)。计时从幂基输入已经写在纸带上开始。此推论在主定理之后另行验证，没有加入主定理的导出数据。
* [标签输入](../oracle/README.md)允许只用相等、加法、乘法生成题设的幂基坐标。它证明一次查询转换的运算上界，并给出仅允许相等测试分支时的查询下界。
* [带符号求和](../extra/pauli.md)单独核查 Las Vegas 变体中一次压缩的期望秩损失。
* [Ordinary.lean](Ordinary.lean) 在 `BinaryCM.point_at_above` 基础上推出手证中的普通曲线方程、确切点数和对应阶的生成元。
* [正式工程的复核说明](../formal/README.md) 另附九库的源码哈希、逐模块检查和 Lean 4.33.1 从空环境进行的内核重放。

这些检查提高了对陈述和机器证明的信心。它们不能替代对数学含义的阅读和外部同行评议，也不为其他实现给出运行时间保证。


## 4. 本轮重新构建与定量单带版

若已有锁定依赖的本地 Git 仓库，可从工程根目录重新构建。以下脚本使用固定提交的 Git 对象，取出一份新的源文件树，先检查无 `.olean`，再用 `lake --no-cache build` 构建并核查公开命题、抽象域解释和逐位版本。需要 Git、Python 3.10+、Lean 4.33.1 和足够的临时空间。工具链本身及其标准库仍来自发行版。

```bash
LEAN_NUM_THREADS=5 python3 -BS checks/rebuild_local.py --all
```

若依赖仓库在另一处，追加 `--deps /path/to/formal/.lake/packages`。[复核记录](logs/recheck-build.log)列出九个锁定提交及检查结果。首次长构建中断后，继续使用同一个全新目录完成了 4,163 项入口构建和 4,481 项全工程构建。中断前产生的对象都是本次从源代码编译的。全工程模块清单含有部分定义，主定理和逐位定理的实际证明闭包均未用到这些定义。

* [原始主入口从空环境重放](logs/recheck-fresh.log)通过。重建导出再次匹配 `clean-exports.sha256`，与归档的区别仍仅为三个显示名后缀，见[逐条比较](logs/recheck-compare.log)及 [Nanoda 检查](logs/recheck-nanoda.log)。
* 重检归档的 [Mathlib 版](logs/recheck-external-proof.log)及[逐位版](logs/recheck-external-bitproof.log)均通过前述六种配置。另复核了[不透明标签输入](logs/recheck-oracle.log)、[带符号投影](logs/recheck-extra.log)以及[七个补充引理模块](../extra/deterministic.log)。
* [定量单带版](../priced/README.md)完整保留公开输入输出约定，把步数上界中的 $k$ 固定为 $2^{2^{1139}}$。证明从独立的带成本见证的 Lean 工程导出。其[声明和证明](../output/singleproof/)分别为 26,989,673 与 725,330,835 字节，声明是完整证明的精确前缀。用无缓存重建时的导出制作压缩包，[另一环境的构建](../priced/logs/compare.log)同样只差三个显示名后缀。

另从本轮的源码包预备版独立解压重建，逐字节对照 `formal/`、`bare/` 和 `priced/` 在包内的 1,073 个文件，均与当前版本相同。[重建和三组导出记录](logs/recheck-source-package.log)列出锁定依赖、构建结果、命题前缀、总声明数和导出摘要。三组新导出都与各自的 `clean-exports.sha256` 完全一致。随后的论文修订、独立补充引理和小例测试不在这些证明的依赖中。

定量版的检查命令如下。首条只复核摘要和声明。第二条运行独立的类型检查。第三条另需第 2 节的 `LEAN4LEAN_433` 和相应外部工具。推荐逐个运行，留出足够的内存。此次六种配置中单次最高常驻内存约 18.2 GiB。

```bash
DLP_STATEMENT=SingleDLP bash checks/external.sh output/singleproof compare
DLP_STATEMENT=SingleDLP bash checks/external.sh output/singleproof nanoda
DLP_STATEMENT=SingleDLP bash checks/external.sh output/singleproof \
    con-ron con-leche leanchecker leanchecker-paranoid lean4lean
```

见定量版的 [Nanoda](../priced/logs/nanoda.log)、[Lean](../priced/logs/leanchecker.log)、[con-ron、con-leche 与 paranoid](../priced/logs/additional.log) 和 [lean4lean](../priced/logs/lean4lean.log) 记录。不同工具的归纳块计数口径与第 1 节相同。多带时间界及其秩和复杂度论证有单独的[数学说明](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/research/adaptive.md)。

## 5. 发布包及完整性

`-source.zip` 是论文、源文件和复核记录。`-complete.zip`、`-bits.zip`、`-single.zip` 另外分别带有 Mathlib、逐位和定量单带的独立命题与证明。任选一份即可阅读源码。仅持有源码包仍可通过编译重建证明。以下命令用于有相应文件时。

```bash
# 在含有四个压缩包的工作区
(cd output/source && sha256sum --check SHA256SUMS)
python3 -BS checks/check_release.py --all --compare-tree

# 只检查一个包，也可以解压到尚不存在的目录
python3 -BS checks/check_release.py output/source/binary-logarithms-single.zip \
    --extract-to /tmp/new-binary-logarithms

# 在已经解压的工程根目录内
sha256sum --check --quiet SHA256SUMS
sha256sum --check --quiet paper/build.sha256
python3 -BS formal/verify-logs.py
python3 -BS checks/replay_adaptive.py
```

[独立包检查器](check_release.py)只用 Python 标准库，检查路径、重复条目、CRC、内部 SHA-256、PDF 与全部章节的清单、导出摘要以及各包共有文件是否完全一致。它也核对七个补充 Lean 文件与重放记录里的摘要。若有相邻的外部 `SHA256SUMS`，还会校验压缩包本身。[有限检验脚本](replay_adaptive.py)逐个运行自适应算法的测试并对照日志，加 `--singular` 可包含需要 NumPy 和 python-flint 的例子。外部摘要应从可信来源取得。摘要和一致性检查无法替代对命题的数学审读以及证明类型检查。

更新文稿后，先运行 `python3 -B paper/build.py`，再运行 `python3 -BS build_release.py --with-proof`。发布脚本会在 PDF 清单过期时停止，并自动逐一比较新包和工作区中的每个文件。
