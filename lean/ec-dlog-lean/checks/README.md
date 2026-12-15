# 椭圆曲线离散对数定理的独立内核检查

从 `lean/ec-dlog-lean/` 运行下列命令。两个目标定理都在 [Verification.lean](../certified/ECSolve/Verification.lean)。

- `ECSolve.elliptic_discrete_logarithm` 给出某个正常数及相应的单带搜索时间界。
- `ECSolve.single_tape` 展开机器、时钟、最小非负解和无解时的输出条件。

请先阅读 [Specification.lean](../certified/ECSolve/Specification.lean) 和独立写出的 [Expected.lean](Expected.lean)，确认问题表述、编码与时间尺度。两条定理的常数均为存在量词。核验记录中的秒数与内存数值只描述检查过程。

## 已检查的文件

| 导出方式 | 独立命题字节数 | 完整证明字节数 | 核验结果 |
|---|---:|---:|---|
| 原始入口 `raw` | 167,460,447 | 678,737,902 | [Nanoda 与 con-leche 均接受](logs/raw.log) |
| 独立命题与直接引用 `linked` | 169,758,701 | 678,749,903 | [Nanoda 接受](logs/linked.log) |

两种方式都先导出独立文件，再逐字节验证它是完整文件的前缀。[检查脚本](inspect_export.py) 核对格式、声明名、声明安全性和公理清单。外部内核负责类型检查。Nanoda 只允许 `propext`、`Classical.choice`、`Quot.sound`，遇到其他公理立即失败。原始入口在 Nanoda 中有 81,087 条声明，在 con-leche 的 `--verified` 模式下有 78,373 条。两种工具对归纳块的清点口径不同。

`raw` 的独立导出对象是 `ECSolve.Specification.SearchAt`。完整文件在这个前缀之后包含两个原定理及其证明依赖。[原始 SHA-256](logs/raw-exports.sha256)

`linked` 还单独编译 [Expected.lean](Expected.lean)。它只导入规格模块和 Mathlib 的实数幂模块，定义两个命题。[Links.lean](Links.lean) 对每个命题给出一条直接引用。检查脚本要求链接定理的类型是相应的命题常量，证明值是原定理常量，两者都没有额外参数。外部内核检查这种赋值是否成立。Lean 有时会把命题定义里的实例证明抽出为辅助引理，直接引用允许由内核检查定义等价。组合导出经 Nanoda 检查的声明总数为 81,097。[组合 SHA-256](logs/linked-exports.sha256)

从发版源码完整构建的 522 个模块中，`ECSolve.Verification` 的本地依赖闭包为 506 个模块。对照初次构建，其中 9 个对象文件的字节不同。[重新导出的命题和证明](logs/rebuild.log) 与初次 `linked` 导出、压缩包解压结果均逐字节一致。

## 用压缩证明离线复验

环境为 Linux、Bash、Python 3、GNU coreutils、zstd 和外部检查器，建议预留至少 3 GiB 临时磁盘空间。以下命令假设 `PROOF` 指向包含两份 `.ndjson.zst`、`archives.sha256`、`exports.sha256` 及 `mode` 的解包目录。若检查程序已有独立安装，直接令 `checkers` 指向其所在目录即可。检查导出本身不需要工程的 Lean 对象文件。

```bash
project="$PWD"
work="$(mktemp -d)"
checkers="$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)/bin"
(cd "$PROOF" && sha256sum -c "$project/checks/logs/archives.sha256")
bash checks/verify-packed.sh "$PROOF" "$checkers" "$work/expanded" nanoda
```

第一道摘要检查使用随源码保存的独立清单。复验脚本还会核对压缩包内的摘要、解压后的明文、规格前缀以及目标声明。可以在末尾再加 `con-leche`，按顺序运行两个检查器。各步日志保存在输出目录下的 `logs/`。从本次压缩证明出发的[离线复验](logs/roundtrip.log)也通过了 Nanoda 检查。录入的配置可见 [Nanoda 原始模式](nanoda.json) 和 [Nanoda 组合模式](nanoda-linked.json)。

## 从源码重建

使用 [Lean 4.30.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.30.0-rc2) 及 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/5450b53e5ddc75d46418fabb605edbf36bd0beb6)。`PACKAGES` 为包含已编译的 `mathlib/` 及同级依赖的目录。[包版本](logs/packages.txt) 与 [506 个本地模块的源码摘要](logs/modules.sha256) 供核对。每个构建或导出的目标目录都应为新路径。

```bash
project="$PWD"
work="$(mktemp -d)"
checkers="$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)/bin"
sha256sum -c checks/logs/modules.sha256 --quiet
python3 certified/check.py "$PACKAGES" --build-dir "$work/objects" --fresh
bash checks/build-exporter.sh "$work/exporter"
exe="$work/exporter/.lake/build/bin/lean4export"
bash checks/export.sh "$project" "$work/objects" "$PACKAGES" "$exe" "$work/linked" linked
bash checks/check-kernels.sh "$work/linked" "$checkers" nanoda
bash checks/pack.sh "$work/linked" "$work/proof"
```

如果还需构建其余独立研究模块，可向 `certified/check.py` 传入 `--all`。两种构建都提供本次导出所需的 `ECSolve.Verification`。

构建脚本从 [lean4export 固定提交](https://github.com/leanprover/lean4export/tree/12581a6b680d8478175596338eb2d53383a323e3) 下载官方源码，核对归档 SHA-256，再用匹配的编译器构建。也可以在 `build-exporter.sh` 的目标目录参数后指定同一源码归档的本地路径。使用相同输入[再次从源码构建导出工具](logs/exporter-rebuild.log)得到相同的可执行文件摘要。外部内核取自 [Lean 4.36.0 发布包](https://github.com/leanprover/lean4/releases/tag/v4.36.0)。两次使用的 Lean 版本对应不同工具。

如需重建只含原定理及其依赖的导出，在同一环境继续运行。

```bash
bash checks/export.sh "$project" "$work/objects" "$PACKAGES" "$exe" "$work/raw"
bash checks/check-kernels.sh "$work/raw" "$checkers" nanoda con-leche
```

[环境记录](logs/environment.txt)、[工具摘要](logs/tools.sha256) 和 [导出工具的源码摘要](logs/exporter-files.sha256) 对应本次 Linux x86-64 运行。文件摘要可能随构建环境改变。对于新导出，应重新执行内容检查与内核检查。`watch.py` 记录进程时间、峰值常驻内存和退出状态。默认上限为 7552 MiB 及 7200 秒，可用 `SOFT_RSS_MIB`、`CHECK_SECONDS` 更改。
