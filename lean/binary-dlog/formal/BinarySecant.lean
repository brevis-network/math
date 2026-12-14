import BinarySecant.DirectDegrees
import BinarySecant.Existence
import BinarySecant.Fast
import BinarySecant.NormNewton
import BinarySecant.NormNu
import BinarySecant.PencilTags
import BinarySecant.RankPlan
import BinarySecant.RatioBudget
import BinarySecant.RatioIff
import BinarySecant.SampleLayout

/-!
# Deterministic binary-field discrete logarithms via one secant pencil

The input of `BinarySecant.run` is a degree and three lists of binary
coefficients, in increasing order of degree. The result gives a period
and either the least exponent or the certificate of nonmembership.
`run_sound` holds for all accepted reports. `run_iff` lists the precise
finite condition for obtaining a report on any admissible input.
`Ready.of_cm` isolates a single point-existence statement.
-/
