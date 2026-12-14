import BinaryCircle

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
    if (`BinaryCircle).isPrefixOf m then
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

#print axioms BinaryCircle.Universal.sound
#print axioms BinaryCircle.Universal.complete
#print axioms BinaryCircle.Universal.run_sound
#print axioms BinaryCircle.Universal.run_complete
#print axioms BinaryCircle.Universal.run_iff
#print axioms BinaryCircle.Universal.direct
#print axioms BinaryCircle.Fields.of_modulus
#print axioms BinaryCircle.Rabin.check_iff
#print axioms BinaryCircle.MarkedConstruction.modulus
#print axioms BinaryCircle.SmallField.Cost.three_searches
#print axioms BinaryCircle.Nu.Extension.weighted_sections
#print axioms BinaryCircle.Nu.Extension.geometric_maps
#print axioms BinaryCircle.FinitePlan.standard_budget
#print axioms BinaryCircle.Gram.controls
#print axioms BinaryCircle.ReportCheck.check_result
