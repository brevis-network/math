import ECIdentity
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Audit every compiled constant from each imported project module.
This supplements the named theorem reports in individual source files.
The totals include private lemmas and generated kernel declarations.
-/
open Lean

run_elab do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut nModules := 0
  let mut nConstants := 0
  let mut nTheorems := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let id := mod.module
    if !id.toString.startsWith "ECIdentity." then continue
    let mut thms := 0
    for c in data.constants do
      if let .axiomInfo a := c then throwError "Project axiom {a.name}"
      if let .thmInfo _ := c then thms := thms + 1
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {c.name} ({id})"
    nModules := nModules + 1
    nConstants := nConstants + data.constants.size
    nTheorems := nTheorems + thms
    logInfo m!"Module audit {id} {data.constants.size} constants {thms} theorem entries"
  unless nModules > 0 && nTheorems > 0 do throwError "No project theorem entries found"
  logInfo m!"Kernel declaration audit passed for {nModules} modules, {nConstants} constants, {nTheorems} theorem entries"
