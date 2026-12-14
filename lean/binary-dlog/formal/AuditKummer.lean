import BinaryKummer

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
    if (`BinaryKummer).isPrefixOf m then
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

#print axioms BinaryKummer.Nontrivial.invariant
#print axioms BinaryKummer.One.invariant
#print axioms BinaryKummer.Geometry.weight_swap
#print axioms BinaryKummer.Orthogonality.pn
#print axioms BinaryKummer.Affine.eigen
#print axioms BinaryKummer.LogData.circle
#print axioms BinaryKummer.Correlation.symmetric
#print axioms BinaryKummer.Correlation.tensor_hyp
#print axioms BinaryKummer.Tensor.Hyp.corrected
#print axioms BinaryKummer.Tensor.Hyp.residual_identity
#print axioms BinaryKummer.Lift.exists_data
#print axioms BinaryKummer.Global.exists_data
#print axioms BinaryKummer.Tensor.Hyp.finrank_eq_one
#print axioms BinaryKummer.Global.Data.local_rank
#print axioms BinaryKummer.Global.Data.exact_rows
#print axioms BinaryKummer.Global.Data.readout
#print axioms BinaryKummer.Full.of_katz
#print axioms BinaryKummer.Family.matrixPair_valid
#print axioms BinaryKummer.Family.smooth_comparisons
#print axioms BinaryKummer.Full.solve_correct
#print axioms BinaryKummer.Family.linear_annihilator
#print axioms BinaryKummer.Family.solve_family
#print axioms BinaryKummer.Family.quotient_solve
#print axioms BinaryKummer.Family.Degrees.short_period
#print axioms BinaryKummer.Family.Degrees.near_power
#print axioms BinaryKummer.Family.Degrees.obstruction
#print axioms BinaryKummer.Family.run_embedded
#print axioms BinaryKummer.Family.quotient_run
#print axioms BinaryKummer.Family.Cost.preprocessing_bound
#print axioms BinaryKummer.main
#print axioms BinaryKummer.near_power
#print axioms BinaryKummer.searched
#print axioms BinaryKummer.Family.runVector_embedded
#print axioms BinaryKummer.Family.Cost.total_bound
#print axioms BinaryKummer.Family.Cost.vector_bound
