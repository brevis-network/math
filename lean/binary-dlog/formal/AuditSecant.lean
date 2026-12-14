import BinarySecant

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
    if (`BinarySecant).isPrefixOf m then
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

#print axioms BinarySecant.run
#print axioms BinarySecant.run_sound
#print axioms BinarySecant.run_complete
#print axioms BinarySecant.run_iff
#print axioms BinarySecant.run_of_traces
#print axioms BinarySecant.Ready.of_cm
#print axioms BinarySecant.Ready.of_above
#print axioms BinarySecant.Parameters.trace_bounds
#print axioms BinarySecant.Prepared.relations
#print axioms BinarySecant.Prepared.rank
#print axioms BinarySecant.Prepared.solution_counts
#print axioms BinaryCircle.Nu.Extension.secant_minor
#print axioms BinaryCircle.Nu.Extension.finite_minor
#print axioms BinaryCircle.Nu.Extension.weighted_sections
#print axioms BinarySecant.Quadric.mixed
#print axioms BinarySecant.Quadric.controls
#print axioms BinarySecant.RatioBudget.standard
#print axioms BinarySecant.DirectDegrees.first_large
#print axioms BinarySecant.DirectDegrees.reduced_40
