import BinaryHecke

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
    if (`BinaryHecke).isPrefixOf m then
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

#print axioms BinaryHecke.Bridge.run_sound
#print axioms BinaryHecke.Bridge.run_complete
#print axioms BinaryHecke.Bridge.run_prepared
#print axioms BinaryHecke.Bridge.Arithmetic.relative
#print axioms BinaryHecke.Bridge.of_direct
#print axioms BinaryHecke.Bridge.of_spectrum
#print axioms BinaryHecke.Old.Certificate.annihilator
#print axioms BinaryHecke.TraceLift.of_family_dense
#print axioms BinaryHecke.TraceLift.separate_of_reduced
#print axioms BinaryHecke.TraceLift.direct_derivative
#print axioms BinaryHecke.Sparse.System.run_correct
#print axioms BinaryHecke.Sparse.System.Correct.residual_ranks
#print axioms BinaryHecke.Cotangent.rank_one
#print axioms BinaryHecke.GaloisBound.Hyp.finrank_le_one
#print axioms BinaryHecke.Finish.compile_relative
#print axioms BinaryHecke.Finish.run_correct
#print axioms BinaryHecke.Finish.Cost.online_bound
#print axioms BinaryHecke.OddPairing.Hyp.minor_dvd
#print axioms BinaryHecke.OddRows.Hyp.cross_rows
#print axioms BinaryHecke.OddCertified.solve_correct
#print axioms BinaryHecke.Model.lang_exists
#print axioms BinaryHecke.Model.data_of_count
#print axioms BinaryHecke.QuotientFibres.geometric
