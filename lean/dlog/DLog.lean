import DLog.BallChecks
import DLog.FastBall
import DLog.FastLinear
import DLog.Measured
import DLog.ScalarCount
import DLog.SelectorWork
import DLog.SmallField
import DLog.SquareSources

/-!
# Exact statements used in the discrete-logarithm manuscript

For the rational algorithm see DLog.Stream.solve, DLog.Stream.solve_correct
and DLog.Measured.main. DLog.Stream.solve_eq and DLog.Direct.solve_eq give
agreement with the mathematical specification. DLog.ReductionSpec.reduce_correct
proves that the Kannan preparation always succeeds. The measured count includes
the recursive calls and the shortest-vector trees.

For the single-coordinate and paired ball solvers, see DLog.FastBall.main
and DLog.FastPair.main. DLog.FastLinear.solve_correct certifies the linear
precision variant. Weighted operation counts, Turing-machine bit costs,
and peak memory are distinguished in the manuscript.
-/
