import BinaryHecke
import Lean.Util.FoldConsts

/-!
# Check the data path for the BinaryHecke

Visit definitions, including opaque bodies when available, starting from
the BinaryHecke computation entry points. Theorem proofs are skipped. This script checks
which operations are referenced. It does not assign a running time to them.
-/

open Lean

/-- A lambda domain is a type and is not evaluated. For instance,
the order of a chosen scalar occurs in the input proof of Full.solve.
Keep its body while skipping this type annotation. -/
private def stripDomains : Expr → Expr
  | .lam _ _ body _ => stripDomains body
  | .letE n _ val body d => .letE n (.sort .zero) (stripDomains val) (stripDomains body) d
  | .forallE .. => .sort .zero
  | .mdata _ body => stripDomains body
  | .app f a => .app (stripDomains f) (stripDomains a)
  | .proj t i body => .proj t i (stripDomains body)
  | e => e

private def reachable (start : Name) : Elab.Command.CommandElabM NameSet := do
  let env ← getEnv
  let mut queue := #[start]
  let mut seen : NameSet := {}
  while !queue.isEmpty do
    let key := queue.back!
    queue := queue.pop
    if seen.contains key then continue
    seen := seen.insert key
    let some decl := env.find? key | continue
    if decl.isTheorem then continue
    if let some body := decl.value? (allowOpaque := true) then
      queue := queue ++ (stripDomains body).getUsedConstants
  return seen

private def checkRoute (entry : Name) (required : List Name) : Elab.Command.CommandElabM Unit := do
  let deps ← reachable entry
  for key in required do
    unless deps.contains key do throwError "Operation {key} missing from {entry}"
  for key in [``orderOf, ``Nat.factorization, ``Classical.choice,
      ``BinaryKummer.Projection.log, ``BinaryKummer.Projection.γ] do
    if deps.contains key then throwError "Unexpected operation {key} in {entry}"
  logInfo m!"Verified {entry}, required dependencies {required}, no excluded operations"

run_cmd do
  checkRoute ``BinaryHecke.Bridge.run [``BinaryHecke.Bridge.pointTable,
    ``BinaryHecke.Sparse.System.run, ``BinaryLog.Linear.solveAffine, ``BinaryLog.Linear.solve,
    ``BinaryHecke.Bridge.extract, ``BinaryHecke.Finish.compile, ``BinaryHecke.Finish.verify,
    ``BinaryHecke.Finish.decoderOK, ``BinaryLog.PrimePower.solve, ``BinaryLog.Execute.solve]
  checkRoute ``BinaryHecke.Finish.prepare [``BinaryHecke.Finish.PlanSearch.ordinate, ``List.find?]
