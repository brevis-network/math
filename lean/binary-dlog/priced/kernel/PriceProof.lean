import QuantPT.PriceEngine

/-!
# Generate the grade theorem for the whole binary program

The resulting declarations live under Pricer.Rules. This command
constructs ordinary theorem values for the kernel and examines no
concrete input to the solver.
-/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option pp.maxSteps 1000
run_cmd liftTermElabM do
  Pricer.prices [`BinaryPT.Raw.computed]
