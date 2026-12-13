# Version 1 timings and classical comparisons

[Version 2 guide](README.md) · [Original release](https://github.com/kzoacn/math/tree/dlog-v1.1)

On the seven solvable examples, baby-step giant-step (BSGS) had the shortest median time in both Python and the Lean interpreter. For $2^x=12\bmod 23$ the Python paired solver took about **94 seconds**, BSGS **0.60 microseconds** and Pollard rho with the order supplied **2.58 microseconds**. The two insoluble examples stop at the membership test in rho.

These timings cover small inputs. They give no estimate of a crossover point. All paired Python runs in the table enumerate short inner intervals and use lattice sums for the outer ball. The generic Lean solver takes its direct prefix branch on these inputs.

## Rebuild the tables from the logs

From `experiments/dlog/`, use a temporary copy to preserve the original tables. The comparison tests and table reconstruction use the Python standard library. The full runs below also need the [experiment dependencies](../README.md).

~~~bash
python3 -B -m unittest discover -s benchmarks -v
tables=$(mktemp -d)
cp -R benchmarks/results/. "$tables/"
python3 -B benchmarks/summarize.py --data "$tables"
diff -ru benchmarks/results "$tables"
~~~

[summarize.py](summarize.py) checks the input coverage, answers, trial counts, branch counters, matching environments, random walk counts and profile totals. It regenerates [matched.csv](results/matched.csv), [profile.csv](results/profile.csv), [all13.csv](results/all13.csv), [lean.csv](results/lean.csv) and [lean-matched.csv](results/lean-matched.csv).

## Python

The order of $g$ is $q$. Each row asks for the least nonnegative exponent or a determination of nonmembership. **The first two time columns use seconds and the last three use microseconds.**

| $p$ | $g$ | $h$ | $q$ | $x$ | Basic (s) | Paired (s) | BSGS (µs) | Rho with $q$ (µs) | Rho with scan (µs) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 2 | 4 | 4 | 2 | 0.680 | 0.248 | 0.421 | 4.389 | 4.474 |
| 7 | 2 | 4 | 3 | 2 | 0.617 | 0.168 | 0.422 | 2.496 | 2.635 |
| 7 | 2 | 3 | 3 | none | 0.915 | 0.797 | 0.450 | 0.210 | 0.325 |
| 11 | 2 | 7 | 10 | 7 | 6.433 | 9.787 | 0.509 | 9.168 | 9.731 |
| 11 | 3 | 5 | 5 | 3 | 5.960 | 16.567 | 0.477 | 2.684 | 2.850 |
| 13 | 2 | 7 | 12 | 11 | 9.950 | 18.952 | 0.534 | 3.818 | 4.267 |
| 13 | 3 | 2 | 3 | none | 7.072 | 59.725 | 0.532 | 0.214 | 0.327 |
| 23 | 2 | 12 | 11 | 10 | 45.760 | 94.011 | 0.596 | 2.584 | 2.878 |
| 23 | 2 | 9 | 11 | 5 | 58.788 | 180.831 | 0.565 | 2.941 | 3.270 |

**Solvers.** [time_solver.py](time_solver.py) takes the median of three runs, each in a fresh interpreter. It times initialization and the solve, excluding interpreter startup, imports, external validation and logging. The raw [basic](results/basic.jsonl) and [paired](results/paired.jsonl) records include CPU and whole-process wall times. The paired logs have `short_boxes == frequencies` and zero `paired_boxes`. A separate [profile](results/profile.jsonl) for $(23,2,12)$ attributed 81.568 of 87.856 seconds to 36,432 lattice sums. Profiling overhead affects that run. [Earlier trials](results/previous.txt) include startup and concurrent checks and are excluded from the table.

**Controls.** [time_classical.py](time_classical.py) takes the median of 21 per-call averages over batches of 4,096 calls. Each BSGS call uses the bound $p-1$ and builds a fresh table, keeping the least exponent on ties. The first rho variant receives the exact order. The second first determines it by a linear scan of powers. Both include the membership test, random starts and partitions, Floyd cycle detection and retries on noninvertible collisions. The generator is seeded once per batch and the outputs are checked after timing. Both rho variants use identical seeds. All calls succeeded within the cap of 512 walks, with no fallback to BSGS. See the [control records](results/classical.jsonl) and [algorithms 3.56 and 3.60 in the Handbook of Applied Cryptography](https://cacr.uwaterloo.ca/hac/about/chap3.pdf#page=20). An [independent test](test_comparison.py) compares all 9,825 nonzero pairs for primes through 47 against enumeration, repeating rho ten times per pair.

**All pairs modulo 13.** A [separate experiment](../verification/README.md#paired-quadrature-modulo-13) computed and checked a common finite weight array in 101.729 seconds. The 144 solves took a further 160.055 seconds, averaging 1.818 seconds per pair including setup. The three control averages were 0.530, 11.187 and 11.672 µs per pair, respectively. Each control batch traversed all pairs 29 times, with 21 batches per method. Independent checks of returned values and the Newton formula are excluded. See the [solver](results/certificate13.jsonl) and [control](results/classical13.jsonl) logs.

## Lean interpreter

[Branch.lean](Branch.lean) proves that the outer radix is at least two exactly when $\lceil\log_2 p\rceil\ge 58$. Below this threshold, [PairedPrimeFieldAnswer.solve](../../../lean/dlog/verification/PairedPrimeField.lean) computes prefix counts by direct comparisons of powers. [LeanControls.lean](LeanControls.lean) rotates the four methods in one process over 12 batches of 256 calls each. For $(23,2,12)$, median per-call times in microseconds were 339.70 for the direct solver, 8.97 for BSGS, 14.12 for rho with known order and 16.60 for rho with a scan. Input reads and answer checks are timed. Compilation, module loading and interpreter startup are excluded. The controls are experimental code. See [all batches](results/lean-controls.csv), the [comparison table](results/lean-matched.csv) and a [separate prefix run](results/lean-prefix.csv).

[LeanTimer.lean](LeanTimer.lean) also invokes [SmallField.run](../../../lean/dlog/DLog/SmallField.lean), a specialized rank-one calculation for $(5,2,4)$. One [timed call](results/lean-rank1.csv) took 134.67 seconds. The [trace](../verification/small.txt) for this input records 45 lattice sums.

## Size of the long interval schedule

[long_plan.py](long_plan.py) counts iterations without allocating the quadrature tables. As an illustration, substitute $n=58$, $d=6$ and $b=60$ into [PairSchedule.proof](../paired.py). For a single frequency, a single choice of windows and only the first quadrature level in each pair, the nested loops would make

$$
1{,}032{,}193 \cdot 8{,}455{,}716{,}865 \cdot (8 \cdot 16{,}384 \cdot 64)^3
\approx 5.15 \cdot 10^{36}
$$

calls to `real_ball`. The first two factors count nodes for the two extrapolations. The other factors count signs, panels and nodes in three coordinate pairs. This [static count](results/long-plan.json) describes the current Python schedule. Each call itself needs several lattice sums. We did not execute that schedule at this scale.

## Collect a new sample

The archived comparison ran on 13 December 2026 on an AMD Ryzen 7 7800X3D under WSL2 with CPython 3.12.12, python-flint 0.9.0 and Lean 4.33.1. Each timed process was pinned to one logical CPU. Other cores were active. Scheduling and clock frequencies may affect the results.

Run the following Bash commands from `experiments/dlog/` on Linux. Adjust or omit `--cpu` according to the available logical CPUs, keeping each comparison group on a common CPU. The full run can take over half an hour.

~~~bash
set -e
data=$(mktemp -d)
cases=(5-2-4 7-2-4 7-2-3 11-2-7 11-3-5 13-2-7 13-3-2 23-2-12 23-2-9)
python3 -B benchmarks/time_classical.py --cpu 4 "${cases[@]}" > "$data/classical.jsonl"
python3 -B benchmarks/time_classical.py --cpu 6 all13 > "$data/classical13.jsonl"
python3 -B benchmarks/time_solver.py --cpu 4 --algorithm basic "${cases[@]}" > "$data/basic.jsonl"
python3 -B benchmarks/time_solver.py --cpu 4 --algorithm paired "${cases[@]}" > "$data/paired.jsonl"
python3 -B benchmarks/time_certificate.py --cpu 6 > "$data/certificate13.jsonl"
for c in 7-2-4 11-2-7 23-2-12
do
  python3 -B benchmarks/profile_paired.py --cpu 14 "$c"
done > "$data/profile.jsonl"
python3 -B benchmarks/long_plan.py > "$data/long-plan.json"
~~~

After [building the Lean library](../../../lean/dlog/README.md), continue in the same shell. The recording script compiles the supplemental entry points in a temporary directory.

~~~bash
cd ../../lean/dlog
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Route.lean
lake env python3 ../../experiments/dlog/benchmarks/run_lean.py check > "$data/check-lean.txt" 2>&1
lake env python3 ../../experiments/dlog/benchmarks/run_lean.py controls --cpu 10 > "$data/lean-controls.csv"
lake env python3 ../../experiments/dlog/benchmarks/run_lean.py prefix --cpu 10 > "$data/lean-prefix.csv"
lake env python3 ../../experiments/dlog/benchmarks/run_lean.py rank1 --cpu 10 > "$data/lean-rank1.csv"
cd ../../experiments/dlog
python3 -B benchmarks/summarize.py --data "$data"
~~~
