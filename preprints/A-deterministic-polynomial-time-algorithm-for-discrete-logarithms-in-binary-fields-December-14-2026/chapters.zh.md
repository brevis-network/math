# 排版与源文件

主文是 [binary-logarithms.tex](build/main.tex)。它列出当前使用的章节。PDF 有章节书签、交叉引用和外部文献链接。数学内容的中文入口为[导读](GUIDE.zh.md)，验证记录见[检查说明](../../lean/binary-dlog/checks/README.md)。

在项目根目录执行

```bash
python3 paper/build.py
```

需要 Python 3.10 以上、TeX Live 的 `pdflatex`、Palatino 字体、fancyhdr 及主文件所列宏包，以及 Poppler 的 `pdftotext`。发布版使用 pdfTeX 1.40.25（TeX Live 2023）。脚本先用主文和正文引用的 31 个章节生成 `output/hexagon/hexagon-source.zip`，将主文件名规范为 `main.tex`。然后在空目录解压，禁用 shell escape，编译三次，检查警告、越界、交叉引用和页码。产物直接写入 `output/pdf/binary-logarithms.pdf`。页眉、页码、书签和文献表均由 TeX 本身生成。

加 `--check` 可比较已有成品与[投稿 ZIP 摘要](hexagon-source.sha256)。加 `--links` 可用 pypdf 校验作者、书签及引用目标。加 `--render` 可用 `pdftoppm` 和 ImageMagick 的 `montage` 在 `tmp/pdfs/publication-preview/` 生成逐页预览和四页缩略图。仓库目录布局下请用 `make RESULT=binary-dlog check-paper`。

构建时固定排版日期，关闭依赖路径和时间的 PDF 标识，生成 [build.sha256](../../scripts/binary-dlog/standalone-paper.sha256)。在项目根目录运行 `sha256sum --check --quiet paper/build.sha256` 可核对驱动程序、被引用的主文章节及成品。使用不同的 TeX Live 或 Python 库版本重新排版时，输出摘要可能改变。

## 章节索引

| 主题 | 文件 |
|---|---|
| 结论、文献及算法次序 | [主文件](build/main.tex) · [概览](build/overview.tex) |
| 带未知乘子的两次插值 | [interpolation.tex](build/interpolation.tex) |
| 辅助域与椭圆曲线 | [parameters.tex](build/parameters.tex) · [cm.tex](build/cm.tex) |
| 方程、真解、模平方下的比例性 | [circles.tex](build/circles.tex) · [secants.tex](build/secants.tex) |
| 合数环消元与基本时间界 | [solution.tex](build/solution.tex) · [cost.tex](build/cost.tex) |
| 快速算法和空间折中 | [fast.tex](build/fast.tex) · [randomized.tex](build/randomized.tex) · [space.tex](build/space.tex) |
| 二次长度的可核验表 | [online.tex](build/online.tex) · [certificate.tex](build/certificate.tex) |
| 预处理后的并行求值和整数同余 | [parallel.tex](build/parallel.tex) |
| 带符号求和、保秩和两遍逐位求解 | [folding.tex](build/folding.tex) |
| 指定平面的快速乘法 | [mixed.tex](build/mixed.tex) |
| 查找失败的约束和限制对偶坐标 | [adaptive.tex](build/adaptive.tex) · [dual.tex](build/dual.tex) |
| 初始核、紧凑逆和逐项位成本 | [blocks.tex](build/blocks.tex) · [compact.tex](build/compact.tex) · [budget.tex](build/budget.tex) |
| 用分块求值和小模数运算恢复像基 | [condense.tex](build/condense.tex) |
| 两次压缩后仅展开核基 | [projector.tex](build/projector.tex) |
| 奇异网格的校正与对偶方程 | [stationary.tex](build/stationary.tex) |
| 缩小充分参数的两种方法 | [迹条件](build/shortparams.tex) · [两张 Frobenius 图](build/shortgraph.tex) |
| 有限实验 | [finite40.tex](build/finite40.tex) · [paired.tex](build/paired.tex) |
| 由加法、乘法和相等测试得到幂基，以及相应的查询下界 | [opaque.tex](build/opaque.tex) · [Lean](../../lean/binary-dlog/oracle/README.md) |
| 核验范围及出处 | [checks.tex](build/checks.tex) · [references.tex](build/references.tex) |

[bundles/](supplement/bundles/) 保存早期的向量丛论证，作为独立数学补充。它有自己的命题、记号与历史核验范围。当前主文、单带证明和公开命题均采用上述割线方法。
