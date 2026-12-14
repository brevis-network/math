import BinaryKummer
import Lean.Util.FoldConsts

/-!
# Check the data path for the Kummer family

Visit definitions, including opaque bodies when available, starting from
the Kummer computation entry points. Theorem proofs are skipped. This script checks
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

run_cmd do
  let matrix ← reachable ``BinaryKummer.Family.quotientPair
  for key in [``BinaryKummer.Family.chooseScalar, ``BinaryKummer.Family.Enumerate.points,
      ``BinaryKummer.Family.Enumerate.traceAt, ``BinaryKummer.Global.characterAt,
      ``BinaryKummer.system, ``BinaryKummer.M, ``BinaryLog.Linear.solve,
      ``BinaryLog.Linear.kernel, ``BinaryLog.Linear.pivot, ``BinaryLog.Linear.gather,
      ``Nat.gcdA] do
    unless matrix.contains key do throwError "Missing matrix operation {key}"
  let solver ← reachable ``BinaryKummer.Family.solve
  for key in [``BinaryKummer.Global.Data.extend,``BinaryKummer.Family.projectedTable,
      ``BinaryKummer.Family.shiftCoords,``BinaryLog.PrimePower.fromBound,
      ``BinaryLog.PrimePower.solve,``BinaryLog.solveWithAdvice,
      ``BinaryLog.Reconstruct.decode,``BinaryLog.solveLinear] do
    unless solver.contains key do throwError "Missing readout operation {key}"
  let run ← reachable ``BinaryKummer.Family.run
  for key in [``BinaryKummer.Family.runTable,``BinaryKummer.Family.matrixPair,
      ``BinaryLog.Linear.solve,``BinaryLog.PrimePower.fromBound,
      ``BinaryLog.Execute.solve,``BinaryLog.Execute.candidate,
      ``BinaryLog.Eliminate.solve,``BinaryLog.solveLinear] do
    unless run.contains key do throwError "Missing executable operation {key}"
  for key in [``orderOf,``Nat.factorization,``Classical.choice,
      ``BinaryLog.Model.exists_full_generator,``BinaryKummer.Projection.log] do
    if run.contains key then throwError "Unexpected executable operation {key}"
  let vector ← reachable ``BinaryKummer.Family.runVector
  for key in [``BinaryKummer.Family.run,``BinaryKummer.Family.defining,
      ``BinaryKummer.Family.Element.root,``BinaryLog.Execute.solve] do
    unless vector.contains key do throwError "Missing concrete operation {key}"
  for key in [``orderOf,``Nat.factorization,``Classical.choice,
      ``BinaryLog.Model.exists_full_generator,``BinaryKummer.Projection.log] do
    if vector.contains key then throwError "Unexpected concrete operation {key}"
  let full ← reachable ``BinaryKummer.Full.solve
  for key in [``BinaryKummer.Full.solveMatrix, ``BinaryKummer.Full.table,
      ``BinaryLog.Linear.solve, ``BinaryLog.PrimePower.solve,
      ``BinaryHecke.Normalize.recoverBase] do
    unless full.contains key do throwError "Missing full-field operation {key}"
  for key in [``orderOf,``Nat.factorization,``BinaryKummer.Projection.log,
      ``BinaryKummer.Projection.γ,``BinaryLog.Model.exists_full_generator,
      ``BinaryKummer.Full.table,``BinaryLog.Pipeline.masked] do
    if matrix.contains key || solver.contains key then
      throwError "Unexpected operation {key}"
  for key in [``orderOf,``Nat.factorization,``BinaryKummer.Projection.log,
      ``BinaryKummer.Projection.γ,``BinaryLog.Model.exists_full_generator] do
    if full.contains key then throwError "Unexpected full-field operation {key}"
  for (entry, deps) in [("Kummer matrix",matrix),("Kummer readout",solver),("Full table",full),("Executable solver",run)] do
    let localNames := deps.toList.filter (fun k =>
      (`BinaryLog).isPrefixOf k || (`BinaryKummer).isPrefixOf k)
    logInfo m!"{entry} reaches the following local declarations {localNames}"
  logInfo m!"Required operations reached. No excluded operation reached."
