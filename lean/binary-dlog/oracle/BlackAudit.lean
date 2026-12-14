import BlackSolve
import BlackSharp
import BlackRegUpper
import BlackFlags

/-!
# Check all proof dependencies of the field-label reduction and its lower bound

Every local declaration, including private helpers and generated
declarations, is checked against the usual three Lean axioms.
-/

open Lean

run_cmd do
  let modules := [`BlackAnswer, `BlackBits, `BlackCalls, `BlackComputeRows,
    `BlackDecision, `BlackDefs, `BlackFind, `BlackInterpolation,
    `BlackLower, `BlackModulus, `BlackPrepare, `BlackReduction,
    `BlackRegisters, `BlackRows, `BlackScale, `BlackSharp,
    `BlackSolve, `BlackRegUpper, `BlackTrace, `BlackFlags]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let header := (← getEnv).header
  let mut seen : List Name := []
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  for m in header.moduleNames, data in header.moduleData do
    if modules.contains m then
      seen := m :: seen
      for decl in data.constants do
        match decl with
        | .axiomInfo _ => throwError "Local axiom {decl.name}"
        | .thmInfo _ => theorems := theorems + 1
        | _ => pure ()
        for dep in ← collectAxioms decl.name do
          unless allowed.contains dep do
            throwError "Unexpected dependency {dep} of {decl.name}"
      count := count + data.constants.size
  for m in modules do
    unless seen.contains m do throwError "Missing module {m}"
  logInfo m!"Checked {seen.length} modules, {count} declarations, {theorems} theorems"

#print axioms BlackDLP.prepareInput
#print axioms BlackDLP.finish
#print axioms BlackDLP.reduce
#print axioms BlackDLP.from_public
#print axioms BlackDLP.oracle_discrete_logarithm
#print axioms BlackDLP.Strategy.lower
#print axioms BlackDLP.RegisterTree.hard_target
#print axioms BlackDLP.RegisterTree.upper_cost
#print axioms BlackDLP.RegisterTree.flags_upper
#print axioms BlackDLP.RegisterTree.Flags.charged
#print axioms BlackDLP.Strategy.upper
#print axioms BlackDLP.Strategy.optimal
