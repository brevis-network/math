# Finite-field discrete logarithms in Lean 4

[Preprint v2.3](../../preprints/Deterministic-discrete-logarithms-in-finite-fields-via-lattice-Gaussian-sums-December-13-2026/paper.pdf) · [Main theorem](DLog/Polyspace/DiscreteLog.lean#L91) · [Natural-number inputs](verification/PrimeField.lean) · [Proof index](formalization.yaml) · [Checks](verification/) · [Python](../../experiments/dlog/CONTINUOUS_PREFIX.md)

The input is a prime $p$, a monic irreducible polynomial $f$ of degree $m$, and nonzero elements $g,h$ of the resulting field of order $q=p^m$. The solver returns the **least nonnegative exponent** satisfying $g^x=h$, or `none` when no exponent exists. There is no generator, order, factorization, auxiliary prime list, lattice basis or approximation certificate in the input.

## Main statements

| Input | Declaration | What it proves |
| --- | --- | --- |
| Quotient field | [`DLog.DiscreteLog.solve_correct`](DLog/Polyspace/DiscreteLog.lean#L51) | Correct result for every promised input. A solution is less than $q-1$. |
| Reduced polynomial representatives | [`DLog.DiscreteLog.coefficients`](DLog/Polyspace/DiscreteLog.lean#L59) | The least $j$ for which $f$ divides $g^j-h$, or a proof that there is no such $j$. |
| All polynomial-basis fields | [`DLog.DiscreteLog.main`](DLog/Polyspace/DiscreteLog.lean#L91) | Correctness, polynomial bit length of each block product and the asymptotic weighted bound. |
| Prime-field units | [`DLog.StreamTransform.solve_correct`](DLog/Polyspace/StreamTransform.lean) · [`prime_main`](DLog/Polyspace/StreamTransform.lean) | Correctness and weighted bound for an executable specialization. |
| Integers $p,g,h$ | [`PrimeFieldAnswer.correct`](verification/PrimeField.lean#L37) · [`main`](verification/PrimeField.lean#L68) | The result stated with natural-number powers and remainders. |

For any fixed nonnegative integer weights $A,a$ and $\varepsilon>0$, the bound for all sufficiently large field sizes is

$$
\operatorname{operations}(R,A,a)\le
\exp\!\left((2\sqrt{6}+\varepsilon)\sqrt{\ln q\,\ln\ln q}\right).
$$

The threshold for this estimate can depend on $A,a,\varepsilon$. Correctness has no size threshold. [FieldInput](DLog/Polyspace/FieldInput.lean) builds the lifted data from the given polynomial and elements. The extension-field wrapper uses noncomputable Mathlib operations for the quotient and polynomial algebra. The [positive transform](DLog/Polyspace/StreamTransform.lean) uses finite rational arithmetic. Its correctness proof compares it with an exact integral over the retained cells.

## Deferred scalar evaluation

Sections 7.2 and 9 of version 2.3 describe the new transform and its checks. The uniform solver remains available. [MomentTransform](DLog/Polyspace/MomentTransform.lean) supplies an alternative executable transform and prime-field solver. Its general-field wrapper uses the same quotient operations as the original.

| Result | Scope |
| --- | --- |
| [MomentDenominator.row_clears](DLog/Polyspace/MomentDenominator.lean) | A least common multiple of the input denominators and of the integers up to twice the degree plus one suffice to clear each divided moment. |
| [MomentTable.compute_eq](DLog/Polyspace/MomentTable.lean) | Read every order from one finite-ring traversal. A magnitude bound on individual terms accounts for cancellation. |
| [MomentSplit.evaluate_eq](DLog/Polyspace/MomentSplit.lean) | Evaluate at any rational scalar by binary splitting. The result agrees exactly with applying Horner's rule to the recovered moments. |
| [MomentStorage.main](DLog/Polyspace/MomentStorage.lean) | Bound intermediate integer sizes on every subinterval of the binary split. |
| [MomentError.Mixed.error](DLog/Polyspace/MomentError.lean) | Bound the centered Taylor remainder using energy extrema and an affine phase for a mixed cell. This estimate supports the separate [ball-arithmetic checks](../../experiments/dlog/MOMENTS.md). |
| [MomentTransform.refines](DLog/Polyspace/MomentTransform.lean) | With adaptive degrees the streamed rule still attains the required positive-frequency tolerance. |
| [MomentTransform.solve_eq and main](DLog/Polyspace/MomentTransform.lean) | The least exponent or nonmembership answer agrees with the original solver. The existing weighted estimate and block-size bound hold for the new schedule. |

At a fixed degree and dyadic approximation to $\pi$, the two exact Taylor integrals agree by `MomentSplit.moments_eq`. Adaptive selection can change the degree and the intermediate approximation. Equality of the final search answers follows from correctness and uniqueness of the least exponent.

For dimension $s$, degree $N$ and unscaled coefficient size $L$, [MomentTable.precision](DLog/Polyspace/MomentTable.lean) bounds the exponent of the table modulus by

$$
4096(s+N+L+1)^9 + (s^2+s+1+2(L+1)+2)N.
$$

The denominator of the later scalar affects the integer evaluation stage. The supplementary [row decoder](verification/MomentRows.lean) proves that centering each order separately also gives the correct rational value. The [workspace estimate](verification/MomentWorkspace.lean) counts bits for the stored modular matrices. These local bounds leave the complete sequential-tape analysis to the paper.

In detail, the face traversal has height at most $5s+2$ and each table has $(N+s+1)^2$ Gaussian residues. Allowing two pending matrices per level and a result, `MomentWorkspace.pack` gives an injective encoding. The table payload is bounded by $82080(s+N+L+1)^{12}$ bits. This estimate excludes the allocator, index bookkeeping, temporary arithmetic and the other stages of the solver.

The Python scalar evaluator uses a different order for cubes of dimension at most four. [MomentLayers.root](verification/MomentLayers.lean) proves that the current and preceding layers suffice to recover every output of a local recurrence with regular and singular edges. The proof assumes the local recurrence and does not certify Python execution. See the [measured example](../../experiments/dlog/verification/moment-memory.txt).

## Build and check

Install [Elan](https://github.com/leanprover/elan). From `lean/dlog/` run

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true verification/PrimeField.lean
lake env lean -DwarningAsError=true verification/PolynomialSpace.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Route.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose DLog
~~~

The [toolchain](lean-toolchain) selects Lean 4.33.1. The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies. The first build needs network access. The full [verification guide](verification/README.md) includes checked source hashes, tests of selected declarations and independent kernel replay. From the repository root, `make RESULT=dlog check-lean` runs the complete set.

## Follow a query through the proof

1. **Construct the field filter.** [FieldInput](DLog/Polyspace/FieldInput.lean) and [Extension](DLog/Polyspace/Extension.lean) lift the arithmetic to characteristic $q$. [PrefixBlocks](DLog/Polyspace/PrefixBlocks.lean) identifies the two digit prefixes and proves the integer height bound.
2. **Find auxiliary primes.** [BlockSupply](DLog/Polyspace/BlockSupply.lean) proves the shift argument and [PrimeSupply](DLog/Polyspace/PrimeSupply.lean) verifies the cap for $n\ge32$. [BlockReduction](DLog/Polyspace/BlockReduction.lean) constructs the multiplier by rational LLL. [BlockPlan](DLog/Polyspace/BlockPlan.lean) orders the blocks. [BlockStream](DLog/Polyspace/BlockStream.lean) regenerates them with the same result.
3. **Replace a finite box by integrals.** [ContinuousWindow](DLog/Polyspace/ContinuousWindow.lean) proves the convolution and truncation formulas. [Subdivision](DLog/Polyspace/Subdivision.lean) bounds visited cells. [CellIntegral](DLog/Polyspace/CellIntegral.lean) maps them to the unit cube. An unused second variable on a coarse axis has unit measure.
4. **Truncate the lattice just once per family.** [MovingPoisson](DLog/Polyspace/MovingPoisson.lean) applies the two Poisson transformations. [UniformTail](DLog/Polyspace/UniformTail.lean) controls all moving centers with one reference ball. [PhaseIncrement](DLog/Polyspace/PhaseIncrement.lean) removes the unbounded reference phase from the exponent to be integrated.
5. **Evaluate each point.** [RationalQuadratic](DLog/Polyspace/RationalQuadratic.lean), [LeafCoefficient](DLog/Polyspace/LeafCoefficient.lean) and [LeafProgram](DLog/Polyspace/LeafProgram.lean) construct a rational quadratic and a prefactor. [FaceMoments](DLog/Polyspace/FaceMoments.lean) derives the integration recurrences, including the singular case. [FacePaths](DLog/Polyspace/FacePaths.lean) recomputes intermediate faces and [ModularIntegral](DLog/Polyspace/ModularIntegral.lean) implements pivot selection, modular transfer and exact recovery.
6. **Round and recover the answer.** [IntegralError](DLog/Polyspace/IntegralError.lean) and [FiniteTransform](DLog/Polyspace/FiniteTransform.lean) combine the numerical bounds. [StreamTransform](DLog/Polyspace/StreamTransform.lean) proves agreement of the actual traversal with this finite sum. [DiscreteLog](DLog/Polyspace/DiscreteLog.lean) uses the resulting estimates in the block reconstruction and the bisection.

## What the weights measure

[ContinuousCost](DLog/Polyspace/ContinuousCost.lean) assigns a price to each prefix in the actual bisection log, selected primes, active boxes and positive-frequency requests. [LeafWork](DLog/Polyspace/LeafWork.lean) proves equality of the measured integer sum and the solver's sum, with a second component equal to the assigned charge. Each lattice visit pays for one complete face calculation, including visits to internal nodes. The parameters allow a factor $2^{AD}$ for local work in rank $D$ and an overall $n^a$ overhead, where $n=\lceil\log_2 q\rceil$.

[Resources](DLog/Polyspace/Resources.lean) gives explicit inequalities for the scanning indices, CRT accumulation, precision, moment dimensions and signed partial sums. [FaceHeight.main](DLog/Polyspace/FaceHeight.lean#L916) bounds intermediate elimination data. In dimension $s$ at Taylor degree $N$, if the absolute values of the input numerators and denominators are at most $2^L$, the chosen exponent of the power-of-two modulus is at most $4096(s+N+L+1)^9$. The paper supplies the full bit-length, time and peak-space analysis on sequential tapes. The proofs make no guarantee about native allocation, the Lean runtime or the Python library.

## Earlier algorithms

The signed-ball solver [FastPair](DLog/FastPair.lean) and the associated [integer wrapper](verification/PairedPrimeField.lean) belong to [v1.1](https://github.com/kzoacn/math/tree/dlog-v1.1). [Stream](DLog/Stream.lean) and [Measured](DLog/Measured.lean) treat discrete Gaussian windows with a larger coefficient $2\sqrt{10}$. The [rank-one example](DLog/SmallField.lean) exercises a separate small numerical solver. These modules retain their own verification and benchmarks.

The Lean project is licensed under [MIT](LICENSE).
