import BinaryLog
import BinaryKummer
import BinaryHecke
import BinaryHermite
import BinaryTwo
import BinaryCircle
import BinarySecant
import BinaryCM
import BinaryPT

/-! Check every declaration again with all nine libraries loaded together. -/

open Lean

run_cmd do
  let header := (← getEnv).header
  let libs := [`BinaryLog,`BinaryKummer,`BinaryHecke,`BinaryHermite,
               `BinaryTwo,`BinaryCircle,`BinarySecant,`BinaryCM,`BinaryPT]
  let permitted := [``propext, ``Quot.sound, ``Classical.choice]
  let mut used : NameSet := {}
  let mut moduleCount : Nat := 0
  let mut partialCount : Nat := 0
  let mut names : NameHashSet := {}
  let mut total : Nat := 0
  let mut theoremCount : Nat := 0
  for lib in libs do
    let mut modules : Nat := 0
    let mut declarations : Nat := 0
    let mut theorems : Nat := 0
    for m in header.moduleNames, data in header.moduleData do
      if lib.isPrefixOf m then
        modules := modules + 1
        declarations := declarations + data.constants.size
        for decl in data.constants do
          names := names.insert decl.name
          if decl.isUnsafe then throwError "Unsafe entry {decl.name} in {m}"
          if decl.isPartial then
            unless decl.name.toString.endsWith "._unsafe_rec" do
              throwError "Unexpected partial entry {decl.name} in {m}"
            partialCount := partialCount + 1
          match decl with
          | .axiomInfo _ => throwError "Local axiom in module {m} at {decl.name}"
          | .thmInfo _ => theorems := theorems + 1
          | _ => pure ()
          for a in ← collectAxioms decl.name do
            unless permitted.contains a do
              throwError "Unapproved dependency {a} in {decl.name}"
            used := used.insert a
    if theorems == 0 then throwError "Missing library {lib}"
    logInfo m!"{lib}   {modules} modules   {declarations} declarations   {theorems} theorems"
    moduleCount := moduleCount + modules
    total := total + declarations
    theoremCount := theoremCount + theorems
  logInfo m!"Checked {moduleCount} modules, {total} declarations and {theoremCount} theorems"
  logInfo m!"Distinct declaration names {names.size}"
  logInfo m!"Project entries marked partial {partialCount}, all ending in ._unsafe_rec"
  logInfo m!"Project entries marked unsafe 0"
  logInfo m!"Transitive axiom dependencies {used.toList}"

#print axioms BinaryDLP.polynomial_time
#print axioms BinaryDLP.arithmetic_correct
#print axioms BinaryDLP.transport
#print axioms BinaryPT.discrete_logarithm
#print axioms BinaryPT.one_tape
#print axioms BinaryPT.total
#print axioms BinaryPT.alphabet
#print axioms BinaryPT.stack_discrete_logarithm
#print axioms BinaryPT.Algorithm.uniform
#print axioms BinaryCM.discrete_logarithm
#print axioms BinaryCM.run_domain
#print axioms BinaryCM.run_correct
#print axioms BinaryCM.ready
#print axioms BinaryCM.point_at_above
#print axioms BinarySecant.Prepared.relations
#print axioms BinarySecant.RatioBudget.standard
