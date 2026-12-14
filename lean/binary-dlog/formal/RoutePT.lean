import BinaryPT
import Lean.Util.FoldConsts

/-!
# Structural checks for the polynomial-time proof

The first checks inspect the evaluator and the one-transition stack
and tape semantics as definitions. Then we trace proof dependencies through
BinaryPT and BinaryDLP. The final pass follows types and values, including
imported proofs, checking safety flags and the standalone statement boundary.
-/

open Lean

/-- A lambda domain is a type and is not evaluated. For instance,
geometric hypotheses in proof annotations are not runtime inputs.
Keep its body while skipping this type annotation. -/
private def propValued : Expr → Bool
  | .forallE _ _ body _ => propValued body
  | .sort .zero => true
  | _ => false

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
    if decl.isTheorem || propValued decl.type then continue
    if let some body := decl.value? (allowOpaque := true) then
      queue := queue ++ (stripDomains body).getUsedConstants
  return seen

private def requireNames (entry : Name) (deps : NameSet) (required : List Name) :
    Elab.Command.CommandElabM Unit := do
  for key in required do
    unless deps.contains key do throwError "Dependency {key} missing from {entry}"
  logInfo m!"Verified {entry} uses {required}"

private def checkCode (entry : Name) (required : List Name) : Elab.Command.CommandElabM Unit := do
  let deps ← reachable entry
  for key in deps.toList do
    if [`BinaryLog,`BinaryKummer,`BinaryHecke,`BinaryHermite,`BinaryTwo,
        `BinaryCircle,`BinarySecant,`BinaryCM].any (·.isPrefixOf key) then
      throwError "Unexpected project operation {key} in {entry}"
  for key in [``orderOf,``Nat.factorization,``Classical.choice] do
    if deps.contains key then throwError "Unexpected operation {key} in {entry}"
  requireNames entry deps required

private def checkConstructors (entry : Name) (expected : List Name) :
    Elab.Command.CommandElabM Unit := do
  let some (.inductInfo info) := (← getEnv).find? entry
    | throwError "No inductive definition {entry}"
  unless info.ctors == expected do
    throwError "Unexpected constructors {info.ctors} in {entry}"
  logInfo m!"Verified all {expected.length} constructors of {entry}"

private def checkProof (entry : Name) (required : List Name) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut queue := #[entry]
  let mut seen : NameSet := {}
  while !queue.isEmpty do
    let key := queue.back!
    queue := queue.pop
    if seen.contains key then continue
    seen := seen.insert key
    unless [`BinaryPT,`_private.BinaryPT,`BinaryDLP,`_private.BinaryDLP].any (·.isPrefixOf key) do
      continue
    let some decl := env.find? key | continue
    if let some body := decl.value? (allowOpaque := true) then
      queue := queue ++ body.getUsedConstants
  requireNames entry seen required

/-- Follow every type and body, traversing imported declarations too.
The statement can use project definitions only from PublicStatement. -/
private def checkClosure (entry : Name) (standalone : Bool) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut queue := #[entry]
  let mut seen : NameHashSet := {}
  let mut localNames : Nat := 0
  while !queue.isEmpty do
    let key := queue.back!
    queue := queue.pop
    if seen.contains key then continue
    seen := seen.insert key
    let some decl := env.find? key | throwError "Missing declaration {key}"
    if decl.isUnsafe || decl.isPartial then
      throwError "Unsafe or partial dependency {key} in {entry}"
    let some idx := env.getModuleIdxFor? key | throwError "No module recorded for {key}"
    let mod := env.header.moduleNames[idx.toNat]!
    if [`BinaryLog,`BinaryKummer,`BinaryHecke,`BinaryHermite,`BinaryTwo,
        `BinaryCircle,`BinarySecant,`BinaryCM,`BinaryPT].any (·.isPrefixOf mod) then
      localNames := localNames + 1
      if standalone && mod != `BinaryPT.PublicStatement then
        throwError "Definition {key} in the statement comes from {mod}"
    for d in decl.getUsedConstantsAsSet do
      unless seen.contains d do queue := queue.push d
  logInfo m!"Closure {entry}   {seen.size} names   {localNames} local   0 unsafe   0 partial"

private def checkPublic : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo proof) := env.find? ``BinaryDLP.polynomial_time
    | throwError "The standalone claim is missing"
  unless proof.type.isConstOf ``BinaryDLP.PolynomialTime do
    throwError "The exported theorem must have exactly the public type"
  let some idx := env.getModuleIdxFor? ``BinaryDLP.PolynomialTime
    | throwError "No defining module for the standalone statement"
  unless env.header.moduleNames[idx.toNat]! == `BinaryPT.PublicStatement do
    throwError "The public specification moved"
  let imports := env.header.moduleData[idx.toNat]!.imports.map (·.module)
  for dep in imports do
    unless (`Init).isPrefixOf dep || (`Mathlib).isPrefixOf dep do
      throwError "Non-Mathlib import {dep} in the standalone statement"
  logInfo m!"Theorem BinaryDLP.polynomial_time has exact type BinaryDLP.PolynomialTime"
  logInfo m!"Imports of BinaryPT.PublicStatement {imports}"
  checkClosure ``BinaryDLP.PolynomialTime true
  checkClosure ``BinaryDLP.polynomial_time false

open BinaryPT BinaryPT.StackVM

example (m : Machine) : Finite (m.Q → View → Option m.Q × Action) := m.finite_tables

example (m : Machine) (q : m.Q) (s : Store) :
    m.step (some q,s) =
    let v := m.trans q (observe s)
    (v.1,perform s v.2) := rfl

example (s : Word) : peek s = (s.head?, s.tail.head?) := rfl

run_cmd do
  checkConstructors ``BinaryPT.Tree [``BinaryPT.Tree.num,``BinaryPT.Tree.pair]
  checkConstructors ``BinaryPT.Prog [``BinaryPT.Prog.prim,``BinaryPT.Prog.pair,``BinaryPT.Prog.seq,``BinaryPT.Prog.branch,``BinaryPT.Prog.loop]
  checkConstructors ``BinaryPT.Prim [``BinaryPT.Prim.copy,``BinaryPT.Prim.lit,``BinaryPT.Prim.left,``BinaryPT.Prim.right,
    ``BinaryPT.Prim.isPair,``BinaryPT.Prim.width,``BinaryPT.Prim.eq,``BinaryPT.Prim.op]
  checkConstructors ``BinaryPT.Op [``BinaryPT.Op.add,``BinaryPT.Op.sub,``BinaryPT.Op.mul,``BinaryPT.Op.div,``BinaryPT.Op.mod,``BinaryPT.Op.pow,``BinaryPT.Op.lt,
    ``BinaryPT.Op.le,``BinaryPT.Op.size,``BinaryPT.Op.log2,``BinaryPT.Op.bit,``BinaryPT.Op.gcd,``BinaryPT.Op.magA,``BinaryPT.Op.magB,``BinaryPT.Op.negA,``BinaryPT.Op.negB]
  checkConstructors ``Edit [``Edit.keep,``Edit.pop,``Edit.pop₂,``Edit.push,``Edit.push₂,``Edit.replace]
  checkCode ``BinaryPT.Prog.eval [``BinaryPT.Prog.iterate,``BinaryPT.Prim.act,``BinaryPT.Op.act,``BinaryPT.Prog.primCost,``BinaryPT.Prog.controlCost]
  checkCode ``Machine.step [``Machine.trans,``observe,``peek,``perform,``Edit.apply]
  checkCode ``BinaryPT.Tree.bits [``BinaryPT.Tree.digits,``Nat.bits]
  checkProof ``Algorithm.uniform [``Request.check,``BinaryPT.Task.tiny_report,
    ``BinaryPT.Task.smooth_report,``Algorithm.large,``CurveBranch.curve_fields,
    ``CurveBranch.coefficients,``CurveBranch.inputs,``CurveBranch.bundle,
    ``PField.prepareCurve,``PField.roots,``PField.presentInject,``PGeoInput.samples,
    ``PPlan.projectedSolve,``cachedSolve,``Finish.report,``Decode.direct,``PField.ph,
    ``BinaryCM.ready,``BinarySecant.Prepared.complete]

  checkProof ``stack_discrete_logarithm [``Raw.stack,``Raw.correct,``Raw.computed,
    ``Algorithm.uniform,``PackWord.runs,``P.stackMachine,``StackVM.Compiled.all,
    ``StackVM.Compiled.loop,``arithmetic,``implements_op_of_verified]
  let raw ← reachable ``Raw.result
  requireNames ``Raw.result raw [``Raw.request,``Raw.solve,``BinarySecant.run,``BinaryPT.Tree.bits]
  for key in raw.toList do
    if (`BinaryCM).isPrefixOf key then
      throwError "Existence-only declaration {key} in computation Raw.result"
  for key in [``orderOf,``Nat.factorization,``Classical.choice,
      ``BinaryKummer.Projection.log,``BinaryKummer.Projection.γ] do
    if raw.contains key then throwError "Unexpected operation {key} in Raw.result"
  checkConstructors ``SingleTape.Phase [``SingleTape.Phase.ready,``SingleTape.Phase.toSecond,
    ``SingleTape.Phase.second,``SingleTape.Phase.forward,``SingleTape.Phase.sweep,
    ``SingleTape.Phase.rewind]
  checkCode ``SingleTape.machine [``Machine.trans,``SingleTape.view,``SingleTape.initial,
    ``SingleTape.advance,``SingleTape.emit]
  checkConstructors ``Turing.TM0.Stmt [``Turing.TM0.Stmt.move,``Turing.TM0.Stmt.write]
  checkProof ``BinaryPT.discrete_logarithm [``BinaryPT.one_tape,``OneTape.answer,``BinaryPT.total,
    ``SingleTape.simulate_tight,``SingleTape.eval_eq,``SingleTape.simulate_step,
    ``Raw.stack,``Algorithm.uniform,``BinaryCM.discrete_logarithm]
  checkProof ``BinaryDLP.polynomial_time [``BinaryDLP.transport,``BinaryDLP.arithmetic_correct,
    ``BinaryPT.one_tape,``BinaryPT.total,``Raw.correct,``Raw.stack,``Algorithm.uniform,
    ``BinaryCM.discrete_logarithm]

set_option maxHeartbeats 0 in
run_cmd checkPublic
