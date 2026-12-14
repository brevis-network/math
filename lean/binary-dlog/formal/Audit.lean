import BinaryLog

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
    if (`BinaryLog).isPrefixOf m then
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

#print axioms BinaryLog.Advice.fixed_degree
#print axioms BinaryLog.Advice.degree_one
#print axioms BinaryLog.Advice.checked
#print axioms BinaryLog.Pipeline.Sound.read
#print axioms BinaryLog.Pipeline.Sound.covers
#print axioms BinaryLog.Pipeline.Sound.injective
#print axioms BinaryLog.Pipeline.Sound.online_correct
#print axioms BinaryLog.Hasse.augmented_span
#print axioms BinaryLog.Gap.no_gap
#print axioms BinaryLog.Moment.inputGram_eq
#print axioms BinaryLog.Reconstruct.decode_correct
#print axioms BinaryLog.Canonical.existsUnique_norm_table
#print axioms BinaryLog.Select.choose_from_basis
#print axioms BinaryLog.Advice.unique_certified
#print axioms BinaryLog.Advice.Certified.solves
#print axioms BinaryLog.Advice.fixed_degree_unique
#print axioms BinaryLog.Search.publicData_sound
#print axioms BinaryLog.Reconstruct.ScalarSystem.system_rank
#print axioms BinaryLog.PublicReduction.from_basis
#print axioms BinaryLog.Offline.with_input_oracle
#print axioms BinaryLog.Work.polynomial
#print axioms BinaryLog.Work.branch_widths
#print axioms BinaryLog.main
#print axioms BinaryLog.Linear.solve_correct
#print axioms BinaryLog.Linear.solveAffine_correct
#print axioms BinaryLog.PrimePower.table_spec
#print axioms BinaryLog.PrimePower.measuredTable_total
#print axioms BinaryHecke.Normalize.recoverBase_correct
#print axioms BinaryLog.Eliminate.solve_prefix
#print axioms BinaryLog.Execute.solve_correct
#print axioms BinaryLog.Execute.Cost.schedule_bound
