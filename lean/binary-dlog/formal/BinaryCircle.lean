import BinaryCircle.BundleAtlas
import BinaryCircle.ChartLabels
import BinaryCircle.Gram
import BinaryCircle.IntegerWidth
import BinaryCircle.LayoutBudget
import BinaryCircle.LocalReduction
import BinaryCircle.Operators
import BinaryCircle.PlaneCechContact
import BinaryCircle.PlaneGeometric
import BinaryCircle.PlaneUnits
import BinaryCircle.RankFields
import BinaryCircle.Ruling
import BinaryCircle.SmallFieldCost
import BinaryCircle.SplitOrbits
import BinaryCircle.Universal
import BinaryCircle.VectorPower
import BinaryCircle.WeightConcrete

/-!
# The two-pencil approach

The ordinary coefficient-list entry point is
`BinaryCircle.Universal.run`. Its accepted answers are sound under
the Lean standard axioms. Its nonfailure theorem exposes the external
geometric hypotheses. The single-pencil proof in `BinarySecant`
removes the vector-bundle input.
-/
