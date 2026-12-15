import DLog

/-!
A structural check on the arithmetic definitions used by the discrete-log
programs. Follow definitions through imported libraries and omit theorem
bodies. This check concerns named dependencies. It does not prove semantic
absence of any method or certify generated machine code.

Run from the directory containing lakefile.toml with
lake env lean -DwarningAsError=true verification/Arithmetic.lean
-/

open Lean in
set_option maxHeartbeats 9000000 in
run_cmd do
  let env ← getEnv
  let base := [``DLog.AuxStream.root, ``DLog.AuxStream.primitiveTest, ``DLog.AuxStream.logarithm,
    ``DLog.AuxStream.findFirst]
  let trial := [``DLog.PrimeStream.Source.accept, ``Nat.minFac]
  let ball := [``DLog.BallSearch.trials, ``DLog.BallSearch.orderCounted, ``DLog.BallSearch.orderResults]
  let excluded := [``Nat.primeFactors, ``Nat.primeFactorsList, ``Nat.factorization,
    ``Nat.divisors, ``Nat.smoothNumbers, ``Nat.smoothNumbersUpTo, ``orderOf]
  let scan (name : Name) (cut : Bool) : Elab.Command.CommandElabM NameSet := do
    let mut todo := [name]
    let mut seen : NameSet := ({} : NameSet).insert name
    for _ in [:200000] do
      let first :: rest := todo | break
      todo := rest
      if cut && (first == ``DLog.PrimeStream.Source.accept ||
          first == ``PrefixBlocks.BlockStream.test) then continue
      let some info := env.find? first | throwError "missing declaration {first}"
      if info.isTheorem then continue
      if let some val := info.value? true then
        for next in val.getUsedConstants do
          if !seen.contains next then
            seen := seen.insert next
            todo := next :: todo
    unless todo.isEmpty do throwError "unfinished dependency scan"
    return seen
  for (name, expected) in [
      (``DLog.MomentTransform.solve, base ++ [``PrefixBlocks.BlockStream.test,
        ``PrefixBlocks.BlockStream.rootIndex, ``DLog.MomentTransform.transform]),
      (``DLog.MomentTransform.prime, base ++ trial ++ [``DLog.MomentTransform.transform]),
      (``DLog.DiscreteLog.solve, base ++ [``PrefixBlocks.BlockStream.test,
        ``PrefixBlocks.BlockStream.rootIndex, ``DLog.StreamTransform.transform]),
      (``DLog.StreamTransform.solve, base ++ trial ++ [``DLog.StreamTransform.transform]),
      (``DLog.Stream.solve, base ++ trial),
      (``DLog.FastBall.solve, base ++ trial ++ ball),
      (``DLog.FastLinear.solve, base ++ trial ++ ball),
      (``DLog.FastPair.solve, base ++ trial ++ ball),
      (``DLog.ShortTheta.run, base),
      (``DLog.SmallField.solve, base)] do
    let seen ← scan name false
    for stage in expected do
      unless seen.contains stage do throwError "{name} misses {stage}"
    for other in excluded do
      if seen.contains other then throwError "{name} references {other}"
    -- Remove the auxiliary-prime predicate and test every remaining path.
    let blocked ← scan name true
    if blocked.contains ``Nat.minFac then throwError "{name} uses minFac outside the auxiliary prime tests"
    logInfo m!"{name}: {seen.toList.length} names, required {expected.length}, excluded {excluded.length}. No minFac outside the auxiliary prime tests."
