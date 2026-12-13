# Discrete logarithms in Lean 4

This project accompanies [*Deterministic discrete logarithms in finite fields via lattice Gaussian sums*](../preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) by Kaiyi Zhang. The main Lean result covers **prime fields**. It proves correctness of an explicit solver and an asymptotic upper bound on a weighted sum of arithmetic operations. The paper gives the bit complexity and space analysis. The [extension-field supplements](verification/README.md#extension-fields) prove selected algebraic and reconstruction results.

## The theorem in two forms

| Inputs | Correctness for every valid input | Correctness and the asymptotic bound |
| --- | --- | --- |
| A prime $p$ and integers $0<g,h<p$ | [`PrimeFieldAnswer.correct`](verification/PrimeField.lean#L36) | [`PrimeFieldAnswer.main`](verification/PrimeField.lean#L67) |
| A prime $p$ and units $g,h$ in $\mathbb Z/p\mathbb Z$ | [`DLog.FastPair.solve_correct`](DLog/FastPair.lean#L38) | [`DLog.FastPair.main`](DLog/FastPair.lean#L61) |

Start with [`PrimeField.lean`](verification/PrimeField.lean). A return value of `some i` gives the **least** $i\ge 0$ satisfying $g^i\bmod p=h$. A return value of `none` rules out every such exponent. The solver needs neither a primitive base nor its order. The primality and range assumptions enter the theorem. The program converts the inputs to units by checking coprimality.

For every fixed $A,c,v\in\mathbb N$ and $\varepsilon>0$, for all sufficiently large primes $p$ and **all** pairs of units, `DLog.FastPair.main` gives correctness together with

$$
\mathrm{operations}(g,h,A,c,v)
\le \exp\!\left((\sqrt{6}+\varepsilon)\sqrt{\ln p\,\ln\ln p}\right).
$$

The [operation count](DLog/FastPair.lean#L57) concerns the paired solver on units. `PrimeFieldAnswer.charge` uses exactly this quantity after conversion. The threshold for the bound may depend on $A,c,v,\varepsilon$. Correctness has no asymptotic threshold. The explicit remainder term in the paper is part of the analysis by hand.

## Build and check

Install [Elan](https://github.com/leanprover/elan) and run these commands **from this directory**. The [toolchain](lean-toolchain) selects Lean 4.33.1. The [Lake manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies. The first build needs network access.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true verification/PrimeField.lean
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose DLog
```

`lake build` builds the library rooted at [`DLog.lean`](DLog.lean). The commands that follow check the natural-number statement, audit the library's transitive axiom dependencies and replay the compiled library. The [verification guide](verification/README.md) gives the recorded results, source hashes and separate commands for the dependency checks, examples and extension-field files.

## How the proof fits together

[`FastPair.lean`](DLog/FastPair.lean) assembles the solver. Its `evaluator` is `SquareTheta.lift AdaptiveTheta.theta`. The proof of [`evaluator_correct`](DLog/FastPair.lean#L23) discharges the accuracy assumption appearing in intermediate theorems. The caller supplies no numerical oracle, lattice reduction or precision certificate.

| Step | Lean modules |
| --- | --- |
| Search signed balls, recover an exponent and reduce it to the least solution | [BallSearch](DLog/BallSearch.lean), [BallSearchBounds](DLog/BallSearchBounds.lean), [BallInputs](DLog/BallInputs.lean) |
| Lift the filter to integers and recover a count from auxiliary primes | [BallLift](DLog/BallLift.lean), [BallCRT](DLog/BallCRT.lean), [BallPhase](DLog/BallPhase.lean), [BallFourier](DLog/BallFourier.lean) |
| Generate auxiliary primes, search their multiplicative groups and combine residues | [PairPrimes](DLog/PairPrimes.lean), [PrimeStream](DLog/PrimeStream.lean), [AuxStream](DLog/AuxStream.lean), [CRT](DLog/CRT.lean) |
| Pair the Gaussian windows and truncate the quadrature | [Plackett](DLog/Plackett.lean), [PairKernel](DLog/PairKernel.lean), [PairWeights](DLog/PairWeights.lean), [PairSparse](DLog/PairSparse.lean), [PairBox](DLog/PairBox.lean) |
| Extrapolate in two shared parameters and bound the accumulated error | [CauchyInterpolation](DLog/CauchyInterpolation.lean), [PairCombine](DLog/PairCombine.lean), [PairStream](DLog/PairStream.lean), [PairResult](DLog/PairResult.lean) |
| Complete squares, apply Poisson summation and extract the ball by interpolation | [PairGram](DLog/PairGram.lean), [PairSquares](DLog/PairSquares.lean), [PairPoisson](DLog/PairPoisson.lean), [PairShellNode](DLog/PairShellNode.lean), [PairShellStream](DLog/PairShellStream.lean) |
| Reduce a rectangular lattice query to a rational square basis of the same rank | [SquareShift](DLog/SquareShift.lean), [SquareApprox](DLog/SquareApprox.lean), [SquareStability](DLog/SquareStability.lean), [SquareTheta](DLog/SquareTheta.lean) |
| Build the parity tables and recover all closest points | [ParityBuild](DLog/ParityBuild.lean), [ParityTable](DLog/ParityTable.lean), [VoronoiQuery](DLog/VoronoiQuery.lean), [ClosestShell](DLog/ClosestShell.lean) |
| Evaluate the lattice Gaussian by normalized duplication | [Duplication](DLog/Duplication.lean), [DuplicationError](DLog/DuplicationError.lean), [AdaptiveGap](DLog/AdaptiveGap.lean), [AdaptiveSchedule](DLog/AdaptiveSchedule.lean), [AdaptiveTheta](DLog/AdaptiveTheta.lean) |
| Bound the event count along the search | [PairTrace](DLog/PairTrace.lean), [PairProducts](DLog/PairProducts.lean), [PairWork](DLog/PairWork.lean), [PairBridge](DLog/PairBridge.lean), [PairLimit](DLog/PairLimit.lean) |

## What the weights measure

Let $n=\lceil\log_2p\rceil$. [`PairBridge.Event`](DLog/PairBridge.lean#L307) indexes work along the selected sequence of queries. The count allows for repeated prime scans and Fourier passes. It includes quadrature products with multiplicity, both extrapolation grids and the shell samples. [`PairShellStream.task_count`](DLog/PairShellStream.lean#L98) equates the sum of the shell counters with the cardinality of the corresponding index type.

[`PairCost.price`](DLog/PairCost.lean#L31) charges $n^c$ for ordinary events. For a lattice sample of rank $D$, [`TableCost.price`](DLog/TableCost.lean#L164) charges

$$
U\,2^{AD}n^c V^v.
$$

- $U$ counts preparation, table scans, parity trials, tied closest points and duplication pairs.
- $V$ includes input lengths, the size of the square representation and the internal precision. For a basis with $m$ rows and $t$ requested bits, [`PairPayload.units`](DLog/PairPayload.lean#L68) defines $x=n+D+m+1+\ell+t$, where $\ell$ sums the binary lengths of the rational basis, translation and frequency entries.
- [`TableCost.local_bounds`](DLog/TableCost.lean#L154) gives $U\le 2^{6D}x^{62}$ and $V\le x^{94}$. [PairShellBudget](DLog/PairShellBudget.lean), [SquarePower](DLog/SquarePower.lean) and [SquareStorage](DLog/SquareStorage.lean) give intermediate bounds on precision and rational heights.

The requested precision depends on the radius. [`PairPayload.units_le`](DLog/PairPayload.lean#L112) and [`PairShellBudget.precision_le`](DLog/PairShellBudget.lean#L115) give $x\le n^{190}t_\ast$ and $t_\ast\le n^{43}(N_\ast+1)^3$. Here $t_\ast$ includes the precision for the Gaussian prefactor and $N_\ast$ bounds the squared ball radius. [`PairCost.price_eventually`](DLog/PairCost.lean#L63) bounds the sum of charges, including the cost of repeated queries.

The cost model permits a polynomial overhead in these sizes and a factor singly exponential in the rank. The paper analyzes the bit operations and workspace required for this computation. For example, [`PairProducts.retained`](DLog/PairProducts.lean#L58) specifies the admissible levels by filtering a finite set. A space-efficient enumeration can generate them depth first. The Lean theorem makes no claim about the allocator, the evaluation order of compiled Lean, or the timing of the [Python experiments](../experiments/).

## Other proved variants

| Variant | Entry points | Result |
| --- | --- | --- |
| One window coordinate at a time | [`DLog.FastBall.main`](DLog/FastBall.lean#L59) | Correctness and a weighted bound with $2\sqrt{2}$ in place of $\sqrt{6}$ |
| Shell interpolation with a different precision schedule | [`DLog.FastLinear.solve_correct`](DLog/FastLinear.lean#L46) | Correctness |
| Prefix boxes with lattice enumeration | [`DLog.Stream.solve_correct`](DLog/Stream.lean#L101), [`DLog.Measured.main`](DLog/Measured.lean#L134) | Correctness and a weighted bound with $2\sqrt{10}$ |
| Explicit rank-one example over $\mathbb F_5$ | [`DLog.SmallField.solve_correct`](DLog/SmallField.lean#L136) | Correctness for all 16 input pairs |

The [machine-readable index](formalization.yaml) records the main declarations, scope and provenance. The Lean sources are distributed under the [MIT license](LICENSE).
