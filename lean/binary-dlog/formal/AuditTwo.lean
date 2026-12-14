import BinaryTwo

/-!
# Verify the complete set of project declarations

All declarations in imported project modules, including private names, are
checked. The separate entry-point report helps locate any unexpected dependency.
-/

open Lean

run_cmd do
  let header := (← getEnv).header
  let mut moduleCount : Nat := 0
  let mut theoremCount : Nat := 0
  let mut declarationCount : Nat := 0
  let mut used : NameSet := {}
  let permitted := [``propext, ``Quot.sound, ``Classical.choice]
  for m in header.moduleNames, contents in header.moduleData do
    if (`BinaryTwo).isPrefixOf m then
      moduleCount := moduleCount + 1
      let mut count : Nat := 0
      for decl in contents.constants do
        match decl with
        | .axiomInfo _ => throwError "Local axiom in module {m} at {decl.name}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        for a in ← collectAxioms decl.name do
          unless permitted.contains a do
            throwError "Unapproved dependency {a} in {decl.name}"
          used := used.insert a
      logInfo m!"{m}   {contents.constants.size} declarations   {count} theorems"
      declarationCount := declarationCount + contents.constants.size
      theoremCount := theoremCount + count
  if theoremCount == 0 then
    throwError "No project theorem was checked"
  logInfo m!"Checked {moduleCount} modules, {declarationCount} declarations and {theoremCount} theorems"
  logInfo m!"Transitive axiom dependencies {used.toList}"

#print axioms BinaryTwo.Isolation.isolate
#print axioms BinaryTwo.Window.transfer
#print axioms BinaryTwo.Mask.decompose
#print axioms BinaryTwo.Mask.bound
#print axioms BinaryTwo.Norm.bound
#print axioms BinaryTwo.Local.bound
#print axioms BinaryTwo.Divide.upgrade
#print axioms BinaryTwo.Multiplicity.approximate_of_fits
#print axioms BinaryTwo.Multiplicity.exact_of_fits
#print axioms BinaryTwo.Carry.bounds
#print axioms BinaryTwo.fit_eq_true
#print axioms BinaryTwo.recover_correct
#print axioms BinaryTwo.direct_correct
#print axioms BinaryTwo.Fast.direct_correct
#print axioms BinaryTwo.Rotation.recover_correct
#print axioms BinaryTwo.Mixed.recover_correct
#print axioms BinaryTwo.DirectSeparation.separates
#print axioms BinaryTwo.PreparedLog.report_sound
#print axioms BinaryTwo.PreparedLog.report_complete
#print axioms BinaryTwo.PreparedCost.standard
#print axioms BinaryTwo.TrialSplit.standard_cost
#print axioms BinaryTwo.Parameters.q_bound_input
