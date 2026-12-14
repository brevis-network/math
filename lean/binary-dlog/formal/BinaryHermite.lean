import BinaryHermite.BitCriterion
import BinaryHermite.Curve
import BinaryHermite.ExplicitBridge
import BinaryHermite.OddCatalog
import BinaryHermite.OddModifications
import BinaryHermite.OddRun
import BinaryHermite.OddSphere
import BinaryHermite.OddSquareRun
import BinaryHermite.OddTransport
import BinaryHermite.PointReport
import BinaryHermite.Ratios
import BinaryHermite.SquareStabilizer

/-!
# Hermite interpolation and the common point-table reductions

BinaryHermite.Ordered.run_correct proves the common-power recovery theorem.
BinaryHermite.PointDecoder.report_sound verifies the order, exponent
and negative certificate without a hypothesis on table correctness.
This library also supplies the composite-ring comparison interfaces.
-/
