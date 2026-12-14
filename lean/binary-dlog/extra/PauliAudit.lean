import Pauli

/-!
# Check all proof dependencies of the independent signed-line result

Every local declaration, including private helpers and generated
declarations, is checked against the usual three Lean axioms.
-/

open Lean

run_cmd do
  let modules := [`PauliBasic, `PauliIntersection, `PauliDefect, `PauliCycle,
    `PauliTwo, `PauliNumeric, `PauliBound, `PauliWalsh, `PauliProjection, `PauliSampling, `Pauli]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let header := (← getEnv).header
  let mut seen : List Name := []
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  for m in header.moduleNames, data in header.moduleData do
    if m.toString.startsWith "Pauli" then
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

#print axioms Pauli.intersection_bound
#print axioms Pauli.defect_supermodular
#print axioms Pauli.common_shift
#print axioms Pauli.StepRule.iterate
#print axioms Pauli.defect_bound
#print axioms Pauli.project_rank
#print axioms Pauli.sample_eq_good
#print axioms Pauli.expected_loss
#print axioms Pauli.expected_fold_loss
#print axioms Pauli.expected_loss_two
#print axioms Pauli.expected_loss_all
#print axioms Pauli.expected_fold_loss_all
