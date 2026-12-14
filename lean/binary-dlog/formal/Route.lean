import BinaryLog
import Lean.Util.FoldConsts

/-!
# Check the data path for the online solver

Visit definitions, including opaque bodies when available, starting from
the two online entry points. Theorem proofs are skipped. This script checks
which operations are referenced. It does not assign a running time to them.
-/

open Lean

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
      queue := queue ++ body.getUsedConstants
  return seen

run_cmd do
  let exec ← reachable ``BinaryLog.Execute.solve
  for key in [``BinaryLog.Execute.candidate,``BinaryLog.Eliminate.solve,
      ``BinaryLog.Execute.readDigits,``BinaryLog.solveLinear] do
    unless exec.contains key do throwError "Missing executable operation {key}"
  for key in [``orderOf,``Nat.factorization,``Classical.choice,
      ``BinaryLog.Model.exists_full_generator,``BinaryLog.Offline.makeCode] do
    if exec.contains key then throwError "Unexpected executable operation {key}"
  let solver ← reachable ``BinaryLog.Advice.solve
  let required := [``BinaryLog.Encode.decode, ``BinaryLog.Pipeline.online,
    ``BinaryLog.Pipeline.answers, ``BinaryLog.Mask.mask,
    ``BinaryLog.Moment.inputGram, ``BinaryLog.Reconstruct.decode,
    ``BinaryLog.Reconstruct.Equations, ``BinaryLog.Reconstruct.readEntry,
    ``Polynomial.rootMultiplicity, ``BinaryLog.solveLinear,
    ``BinaryLog.bezoutExponent, ``Nat.gcdA]
  for key in required do
    unless solver.contains key do throwError "Missing operation {key}"
  let verifier ← reachable ``BinaryLog.PublicReduction.verify
  for key in [``BinaryLog.Canonical.predicted, ``BinaryLog.Canonical.assemble,
      ``BinaryLog.Canonical.merge, ``Nat.gcd] do
    unless verifier.contains key do throwError "Missing operation {key}"
  let search ← reachable ``BinaryLog.Search.publicData
  for key in [``BinaryLog.Search.elements, ``BinaryLog.Search.passPoint,
      ``BinaryLog.Search.passScalar, ``BinaryLog.Select.candidate, ``List.find?] do
    unless search.contains key do throwError "Missing operation {key}"
  for key in [``orderOf, ``Nat.factorization, ``BinaryLog.Offline.fill, ``BinaryLog.Offline.makeCode,
      ``BinaryLog.Model.exists_full_generator,
      ``BinaryLog.Model.exists_norm_logs, ``BinaryLog.Pipeline.masked,
      ``BinaryLog.Moment.pairedPoly] do
    if solver.contains key || verifier.contains key || search.contains key then
      throwError "Unexpected operation {key}"
  for (entry, deps) in [("Online solver", solver), ("Verifier", verifier),
      ("Public search", search)] do
    let localNames := deps.toList.filter (fun k => (`BinaryLog).isPrefixOf k)
    logInfo m!"{entry} reaches the following local declarations {localNames}"
  logInfo m!"Required operations reached. No excluded operation reached."
