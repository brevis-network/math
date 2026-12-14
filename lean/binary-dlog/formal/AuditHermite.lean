import BinaryHermite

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
    if (`BinaryHermite).isPrefixOf m then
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

#print axioms BinaryHermite.Isolation.isolate
#print axioms BinaryHermite.Mask.omega_spec
#print axioms BinaryHermite.Transfer.both
#print axioms BinaryHermite.Equations.sparse
#print axioms BinaryHermite.Multiply.sparse
#print axioms BinaryHermite.Local.local_dvd
#print axioms BinaryHermite.Projection.recover
#print axioms BinaryHermite.Divisibility.one
#print axioms BinaryHermite.Divisibility.all
#print axioms BinaryHermite.pick_outside
#print axioms BinaryHermite.Carry.simultaneous
#print axioms BinaryHermite.recover_correct
#print axioms BinaryHermite.Ordered.run_correct
#print axioms BinaryHermite.Ordered.solveCount_bound
#print axioms BinaryHermite.PointDecoder.report_sound
#print axioms BinaryHermite.PointDecoder.report_complete
#print axioms BinaryHermite.Report.certificate
#print axioms BinaryHermite.Square.lift_unique
#print axioms BinaryHermite.Square.root_difference
#print axioms BinaryHermite.OddHecke.square_cross
#print axioms BinaryHermite.OddHecke.Flags.square_norm
#print axioms BinaryCircle.Data.logs_relative
