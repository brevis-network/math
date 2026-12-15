import DLog.Polyspace.Resources
import DLog.Polyspace.FaceHeight
import DLog.Polyspace.MomentError
import DLog.Polyspace.MomentStorage
import DLog.Polyspace.MomentTransform
import DLog.BallChecks
import DLog.FastBall
import DLog.FastLinear
import DLog.Measured
import DLog.ScalarCount
import DLog.SelectorWork
import DLog.SmallField
import DLog.SquareSources

/-!
# Deterministic discrete logarithms in finite fields

Version 2 uses digit prefixes, a continuous Gaussian expansion, partial
Poisson summation, streamed lattice enumeration and modular integration.
Start with DLog.DiscreteLog.solve_correct, DLog.DiscreteLog.coefficients
and DLog.DiscreteLog.main. DLog.StreamTransform.solve is an executable
prime-field specialization. The weighted count is distinct from the
multitape bit-time and peak space estimates in the manuscript.

DLog.MomentTransform uses adaptive Taylor degrees, a common table of
unscaled moments and binary splitting. DLog.MomentTransform.solve_eq
compares its answer with the original solver. DLog.MomentError.Mixed.error
justifies the centered Taylor bound in the mixed-box experiments.

The earlier discrete-window and signed-ball developments remain available.
DLog.Measured.main concerns the discrete-window solver. DLog.FastPair.main
concerns the version 1 paired signed-ball algorithm.
-/
