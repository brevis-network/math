# Experiments

Each project contains its own dependencies, test programs, and data.

| Project | Subject | Records |
| --- | --- | --- |
| [`ec-dlog-sqrt12`](ec-dlog-sqrt12/) | Seven finite checks for the single-tape algorithm | [Tape access](ec-dlog-sqrt12/check_locality.py) · [Gaussian sums](ec-dlog-sqrt12/check_gaussian.py) · [Expected output](ec-dlog-sqrt12/finite-tests.txt) |
| [`ec-dlog-lean`](ec-dlog-lean/) | Seven small fields, points, word lengths and net weights | [Independent checks](ec-dlog-lean/check_examples.py) · [Outputs](ec-dlog-lean/expected.txt) |
| [`ec-dlog`](ec-dlog/) | Elliptic nets, Gaussian sums and cyclic quotients | [Examples from the paper](ec-dlog/paper_examples.py) · [Original checks](ec-dlog/checks/) · [Supplement](ec-dlog/research/) |
| [`binary-dlog`](binary-dlog/) | Binary fields, interpolation and elliptic curves | [Reference implementation](binary-dlog/reference/) · [Independent certificates](binary-dlog/tests/check_published.py) · [Test records](binary-dlog/tests/logs/) |
| [`dlog`](dlog/) | Finite-field discrete logarithms in polynomial space | [Solver](dlog/continuous_prefix.py) · [Moving axes](dlog/MOMENTS.md) · [Checks](dlog/verification/) · [Benchmarks](dlog/benchmarks/) · [Raw data](dlog/benchmarks/results/) |

Follow the instructions in the project directory to run the experiments or regenerate the tables.

[All results](../CONTENTS.md)
