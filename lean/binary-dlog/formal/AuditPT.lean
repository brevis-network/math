import BinaryPT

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
    if (`BinaryPT).isPrefixOf m then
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

#print axioms BinaryDLP.polynomial_time
#print axioms BinaryDLP.arithmetic_correct
#print axioms BinaryDLP.transport
#print axioms BinaryPT.discrete_logarithm
#print axioms BinaryPT.one_tape
#print axioms BinaryPT.total
#print axioms BinaryPT.alphabet
#print axioms BinaryPT.SingleTape.simulate_tight
#print axioms BinaryPT.SingleTape.eval_eq
#print axioms BinaryPT.stack_discrete_logarithm
#print axioms BinaryPT.Raw.correct
#print axioms BinaryPT.Raw.reject
#print axioms BinaryPT.Raw.stack
#print axioms BinaryPT.arithmetic
#print axioms BinaryPT.P.stackMachine
#print axioms BinaryPT.Algorithm.logarithm
#print axioms BinaryPT.Algorithm.machine
#print axioms BinaryPT.Algorithm.uniform
#print axioms BinaryPT.Algorithm.large
#print axioms BinaryPT.CurveBranch.report_of_queries
#print axioms BinaryPT.PGeoInput.samples
#print axioms BinaryPT.Finish.report
#print axioms BinaryPT.cachedSolve
#print axioms BinaryPT.Request.test_iff
#print axioms BinaryPT.P.machine
#print axioms BinaryPT.StackVM.Machine.finite_tables
#print axioms BinaryPT.StackVM.Machine.Runs.iterate
#print axioms BinaryCM.discrete_logarithm
#print axioms BinaryCM.ready
