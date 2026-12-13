# Polynomial-space solver and classical comparisons

[Raw solves](results/continuous.jsonl) · [Raw controls](results/continuous-controls.jsonl) · [Full precision and ranges](results/continuous.csv) · [Field examples](../CONTINUOUS_PREFIX.md) · [Earlier benchmarks](legacy.md)

All four programs solve the same nine prime-field instances. The new solver uses the short-axis case of the continuous prefix method. It computes lattice sums, inverts the Fourier weights and reconstructs the counts from blocks. The two cases outside the subgroup end at the membership test for Pollard rho.

## Per-call wall time

The solver column is in **seconds**. The three control columns are in **microseconds**. As in the paper, $o$ denotes the order of $g$. The raw timing files store this order under `q`. The entry `none` means that the target is outside the subgroup. The last column counts lattice sums performed by the polynomial-space program.

| $p$ | $g$ | $h$ | $o$ | Least $x$ | v2 (s) | BSGS (µs) | Rho, known $o$ (µs) | Rho, scan (µs) | Lattice sums |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 2 | 4 | 4 | 2 | 1.190 | 0.427 | 4.226 | 4.369 | 4,136 |
| 7 | 2 | 4 | 3 | 2 | 1.442 | 0.426 | 2.472 | 2.594 | 7,386 |
| 7 | 2 | 3 | 3 | none | 2.783 | 0.506 | 0.254 | 0.376 | 7,416 |
| 11 | 2 | 7 | 10 | 7 | 33.363 | 0.547 | 8.804 | 9.117 | 149,740 |
| 11 | 3 | 5 | 5 | 3 | 33.568 | 0.471 | 2.623 | 2.794 | 117,920 |
| 13 | 2 | 7 | 12 | 11 | 54.365 | 0.529 | 3.720 | 4.010 | 292,608 |
| 13 | 3 | 2 | 3 | none | 46.544 | 0.524 | 0.216 | 0.328 | 149,184 |
| 23 | 2 | 12 | 11 | 10 | 468.163 | 0.595 | 2.471 | 2.761 | 2,724,304 |
| 23 | 2 | 9 | 11 | 5 | 453.182 | 0.562 | 2.895 | 3.177 | 2,393,028 |

None of these inputs exercises the full long-axis integration schedule. These observations give no estimate of an asymptotic crossover. The [scale calculation](../CONTINUOUS_PREFIX.md#independent-checks) illustrates the large constants.

## Measurement protocol

- **Hardware and software.** The archived runs used CPython 3.12.12 under Linux on WSL2, one logical CPU (4) of an AMD Ryzen 7 7800X3D. Other cores were active. The solver used python-flint 0.9.0.
- **Polynomial-space method.** [time_solver.py](time_solver.py) started a fresh interpreter for each trial. The table gives the median of three wall times including initialization and search. Interpreter startup, imports, reference checks and logging are excluded. The logs also record process wall time, CPU time, peak resident set size and the exact prefix traces. Measured process memory includes the interpreter and libraries.
- **Interruption.** An external time limit stopped the initial solver command during the second trial of $(23,2,9)$. The first 17 completed observations were retained. The unfinished trial was restarted with `--start-run 2 --runs 1` and all nine third trials were then collected. Each recorded trial occurs exactly once.
- **Controls.** [time_classical.py](time_classical.py) rotated the order of the three methods over 21 batches of 4,096 calls per input and method. Each entry is the median per-call batch average. Output validation follows the timed interval. BSGS uses the bound $p-1$ and rebuilds its table on each call, keeping the smallest exponent on ties.
- **Pollard rho.** One version receives $o$. The other first computes it by a linear scan of powers. Both include the membership check, randomized partitions and starts, Floyd cycle detection and retries after noninvertible collisions. The random generator is initialized per batch outside timing. The two versions use matching seeds. Exhausting 512 walks raises an error. The [tests](test_comparison.py) check both membership and least exponents against exhaustive search.

The [extension-field series](../verification/prefix-summary.csv) used separate runs. Some inputs occur in both series and have distinct measured medians.

## Rebuild the table

From `experiments/dlog/benchmarks/`, use a temporary directory to leave the archived records untouched.

~~~bash
data=$(mktemp -d)
cp results/continuous*.jsonl "$data/"
python3 -B summarize_continuous.py --data "$data"
diff -u results/continuous.csv "$data/continuous.csv"
~~~

[The summarizer](summarize_continuous.py) checks the inputs, answers, prefix traces, branch counters, logical CPU, trial numbers, batch sizes, seeds and matching random walk counts. At the repository root, `make RESULT=dlog check-results` also checks the other series and the cell count.

## Collect a new series

The full solver command can take about an hour on comparable hardware. In Bash on Linux, change `--cpu 4` to an available logical CPU. Use the same CPU for both commands. Install the [Python dependencies](../requirements.txt) first.

~~~bash
data=$(mktemp -d)
cases=(5-2-4 7-2-4 7-2-3 11-2-7 11-3-5 13-2-7 13-3-2 23-2-12 23-2-9)
python3 -B time_solver.py --cpu 4 --algorithm continuous --runs 3 "${cases[@]}" > "$data/continuous.jsonl"
python3 -B time_classical.py --cpu 4 "${cases[@]}" > "$data/continuous-controls.jsonl"
python3 -B summarize_continuous.py --data "$data"
~~~

The [version 1 report](legacy.md) includes the signed-ball method, an earlier rectangular method, paired quadrature and the separate Lean interpreter timings. The Lean branch proof in this directory refers to that version.
