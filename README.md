# Math

Mathematical preprints, Lean formalizations, and reproducible experiments.

[Contents](CONTENTS.md) · [Version history](history.md) · [Licenses](LICENSE)

## Results

| Project | Preprint | Formalization | Experiments |
| --- | --- | --- | --- |
| `dlog` | [Deterministic discrete logarithms in finite fields via lattice Gaussian sums](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/) · [PDF](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) | [Lean](lean/dlog/) · [Theorems](lean/dlog/formalization.yaml) | [Code](experiments/dlog/) · [Benchmarks](experiments/dlog/benchmarks/) |

Each preprint has its own directory with the paper, sources, and citation metadata. The same project name identifies the corresponding materials under [`lean/`](lean/), [`experiments/`](experiments/), and [`scripts/`](scripts/).

## Reproduce a result

Run `make list` to see the available projects. To regenerate the discrete logarithm tables, run

```sh
make RESULT=dlog check-results
```

The [project guide](preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/README.md#reproduction) lists dependencies and commands for the paper, proofs, and experiments. The [version history](history.md) links to the tagged snapshots cited in each paper.
