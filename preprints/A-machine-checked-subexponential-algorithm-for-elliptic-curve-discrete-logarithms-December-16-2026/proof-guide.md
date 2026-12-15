# A route through the proof

Start from the [two independent propositions](../../lean/ec-dlog-lean/checks/Expected.lean) and the [actual input and output types](../../lean/ec-dlog-lean/certified/ECSolve/Specification.lean). The predicates describe a valid-input computation. An arbitrary bit string may fail to represent a field or a curve. For every field size the same finite alphabet and transition table are used.

The central obstacle is twofold. A solution makes a net value vanish precisely where a conventional quotient could divide by zero. Even a well-defined sum of weights may cancel in small characteristic. The construction resolves the first issue by a homogeneous identity and the second by searching only intervals with at most one surviving term.

| Paper | What is established | Selected source |
| --- | --- | --- |
| [`2](build/specification.tex) | Explicit polynomial-basis fields and an injective prefix code. The period and logarithm are preserved by field isomorphisms. | [Wire](../../lean/ec-dlog-lean/certified/ECSolve/Wire.lean), [Present](../../lean/ec-dlog-lean/certified/ECSolve/Present.lean) |
| [`3](build/primary.tex) | A computable positive integer at most $2(q+1)$ kills every rational point. The proof needs this property without identifying the integer with the curve order. | [CountAnnihilatorPT](../../lean/ec-dlog-lean/certified/ECSolve/CountAnnihilatorPT.lean), [PrimaryFull](../../lean/ec-dlog-lean/certified/ECSolve/PrimaryFull.lean) |
| [`4](build/net.tex) | After primary reductions an odd end point $m$ is nonzero in the field. The weight on an orbit is supported exactly on the required relation. | [RankTwo](../../lean/ec-dlog-lean/certified/ECSolve/RankTwo.lean), [Gate](../../lean/ec-dlog-lean/certified/ECSolve/Gate.lean), [Normalize](../../lean/ec-dlog-lean/certified/ECSolve/Normalize.lean) |
| [`5](build/reconstruction.tex) | A common multiplier clears the needed expressions and is nonzero at the destination. A linear system recovers the value without revealing this multiplier. | [HeightControl](../../lean/ec-dlog-lean/certified/ECSolve/HeightControl.lean), [DegreeValue](../../lean/ec-dlog-lean/certified/ECSolve/DegreeValue.lean) |
| [`6](build/expansion.tex) | Truncated theta expressions give ordinary polynomial representatives and box sums with quadratic exponents. Modular reconstruction reduces them to phase calls. | [ExpandPProgram](../../lean/ec-dlog-lean/certified/ECSolve/ExpandPProgram.lean), [ScalarExact](../../lean/ec-dlog-lean/certified/ECSolve/ScalarExact.lean) |
| [`7](build/phase.tex) | One rational program approximates the phase sums with a proved error guarantee and bounded bit cost. | [Gauss](../../lean/ec-dlog-lean/certified/ECSolve/Gauss.lean), [HKZRoutine](../../lean/ec-dlog-lean/certified/ECSolve/HKZRoutine.lean) |
| [`8](build/time.tex) | The machine constructs the expanded input itself. The program and transition counts yield a common clock over all curves of field size $q$. | [Integration](../../lean/ec-dlog-lean/certified/ECSolve/Integration.lean), [Verification](../../lean/ec-dlog-lean/certified/ECSolve/Verification.lean), [TunedResult](../../lean/ec-dlog-lean/certified/ECSolve/TunedResult.lean) |

## Three points to check closely

1. The period search tests successively doubled endpoints, capped at $m$. The first endpoint reaching the positive period $r$ is below $2r$. There is exactly one nonzero weight in the tested interval at that step. The second search stays in $[0,r)$.
2. Branch denominators can vanish identically. The recovery proof uses cross multiplication, projection and cancellation at the destination. It does not divide by a potentially vanishing branch series.
3. `BinaryPT.P` quantifies over a fixed program before any input. The final [TM0 theorem](../../lean/ec-dlog-lean/certified/ECSolve/Verification.lean) exposes the start tape, the halt condition, the clock and the mathematical output. The clock bounds the actual run from above.

[Kernel checks](../../lean/ec-dlog-lean/checks/) · [Reproduction](../../scripts/ec-dlog-lean/) · [Complete paper](paper.pdf)
