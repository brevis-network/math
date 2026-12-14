import BitDLPSolve

/-!
# Reachable declarations of the proposition and its proof

Traverse constants in types and bodies using Lean's dependency relation.
Keep the set of full names separate from the per-module record count.
Generated equations may have the same name in more than one module.
-/
open Lean

#check BitDLP.polynomial_time
#print axioms BitDLP.polynomial_time

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let libs := [`BinaryLog,`BinaryKummer,`BinaryHecke,`BinaryHermite,`BinaryTwo,`BinaryCircle,
    `BinarySecant,`BinaryCM,`BinaryPT,`Standalone,
    `BitDLPArithmetic, `BitDLPBridge, `BitDLPEquivalence, `BitDLPNumbers, `BitDLPReverse, `BitDLPSolve, `BitDLPStatement, `BitDLPTape, `BitDLPValid]
  let mut moduleCount : Nat := 0
  let mut importedCount : Nat := 0
  let mut unsafeCount : Nat := 0
  let mut partialCount : Nat := 0
  let mut projectNames : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if libs.any (·.isPrefixOf m) then
      moduleCount := moduleCount + 1
      for ci in data.constants do
        importedCount := importedCount+1
        projectNames := projectNames.insert ci.name
        if ci.isUnsafe then unsafeCount := unsafeCount+1
        if ci.isPartial then partialCount := partialCount+1
  logInfo m!"Imported project modules {moduleCount}, records {importedCount}, distinct names {projectNames.toList.length}, unsafe {unsafeCount}, partial {partialCount}."
  let some (.thmInfo thm) := env.find? ``BitDLP.polynomial_time | throwError "No theorem"
  unless thm.type == mkConst ``BitDLP.PolynomialTime do throwError "Unexpected theorem type"
  logInfo m!"Direct proof constants {thm.value.getUsedConstantsAsSet.toList}"
  let permitted := [``propext,``Quot.sound,``Classical.choice]
  for root in [``BitDLP.PolynomialTime, ``BitDLP.polynomial_time] do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    let mut project : NameSet := {}
    let mut axioms : NameSet := {}
    let mut theoremCount : Nat := 0
    let mut projectTheorems : Nat := 0
    while !todo.isEmpty do
      let key := todo.back!
      todo := todo.pop
      if seen.contains key then continue
      seen := seen.insert key
      let some ci := env.find? key | throwError "Missing {key}"
      if ci.isUnsafe || ci.isPartial then throwError "Replay would skip dependency {key}"
      if ci.isTheorem then theoremCount := theoremCount + 1
      if projectNames.contains key then
        project := project.insert key
        if ci.isTheorem then projectTheorems := projectTheorems + 1
      if let .axiomInfo _ := ci then
        unless permitted.contains key do throwError "Unapproved axiom {key}"
        axioms := axioms.insert key
      for name in ci.getUsedConstantsAsSet do
        todo := todo.push name
    let mut relevant : NameSet := {}
    let mut records : Nat := 0
    for m in env.header.moduleNames, data in env.header.moduleData do
      if libs.any (·.isPrefixOf m) then
        for ci in data.constants do
          if project.contains ci.name then
            relevant := relevant.insert m
            records := records+1
    logInfo m!"{root} closure {seen.toList.length} names including {theoremCount} theorems, project {project.toList.length} names including {projectTheorems} theorems."
    logInfo m!"Matching project records {records}, modules {relevant.toList.length}."
    logInfo m!"Axioms {axioms.toList}, unsafe 0, partial 0."
    if root == ``BitDLP.PolynomialTime then
      for m in relevant do
        unless m == `BitDLPStatement do throwError "Unexpected specification import {m}"
      for key in seen do
        let some idx := env.getModuleIdxFor? key | throwError "Missing module for {key}"
        let m := env.header.moduleNames[idx.toNat]!
        unless (`Init).isPrefixOf m || m == `BitDLPStatement do
          throwError "Unexpected module {m} in statement at {key}"
      for k in [``BitDLP.run, ``BitDLP.step, ``BitDLP.cells, ``BitDLP.Valid, ``BitDLP.Answer,
                ``BitDLP.mul, ``BitDLP.pow, ``BitDLP.digits, ``BitDLP.Table, ``BitDLP.Action] do
        unless seen.contains k do throwError "Missing statement dependency {k}"
      logInfo "Verified that the statement uses only BitDLPStatement and Init."
    else
      for key in [``BitDLP.eqMod_iff, ``BitDLP.valid_iff, ``BitDLP.correct_iff, ``BitDLP.machine,
                  ``BinaryDLP.polynomial_time, ``BinaryDLP.transport, ``BinaryDLP.arithmetic_correct, ``BinaryPT.one_tape,
                  ``BinaryPT.alphabet, ``BinaryPT.Raw.correct, ``BinaryPT.Raw.reject, ``BinaryPT.total,
                  ``BinaryPT.Raw.stack, ``BinaryPT.P.stackMachine, ``BinaryPT.Algorithm.uniform,
                  ``BinaryPT.arithmetic, ``BinaryPT.SingleTape.simulate_tight,
                  ``BinaryPT.SingleTape.simulate_step, ``BinaryCM.discrete_logarithm,
                  ``Turing.TM0.step, ``Turing.TM0.Machine.map_step] do
        unless seen.contains key do throwError "Missing proof dependency {key}"
      logInfo m!"Includes previous high-level theorem BinaryPT.discrete_logarithm = {seen.contains ``BinaryPT.discrete_logarithm}"
      logInfo m!"Required proof dependencies verified."
