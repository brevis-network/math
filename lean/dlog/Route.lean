import DLog

/-!
# Structural check of the continuous solvers and earlier variants

Walk the syntactic dependencies of the values and types of definitions
within this library. Theorem bodies are skipped. This guards against an
accidental call to a direct reference sum or exhaustive matrix search.
The ball entry points include a direct prefix scan for the finitely many
small bit lengths at which the selected outer radix is one. The scan of
definitions gives no claim about the compiler or complexity.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut lib : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`DLog).isPrefixOf modName then
      for name in data.constNames do
        lib := lib.insert name
  let base := [``DLog.PrimeStream.solve, ``DLog.PrimeStream.Source.cofactors,
    ``DLog.AuxStream.prepare, ``DLog.AuxStream.negative, ``DLog.AuxStream.logarithm,
    ``DLog.ProductStream.sum, ``DLog.BallStream.accumulate, ``DLog.FastMatrix.det,
    ``DLog.RationalFrameSum.input, ``DLog.RationalGeometry.angle,
    ``DLog.Gaussian.bRat, ``DLog.Exponentials.Scalar.evaluate, ``DLog.Direct.split,
    ``DLog.Kannan.reduce, ``DLog.GramShortest.search, ``DLog.ExactReduction.complete,
    ``DLog.RationalLLL.lll, ``DLog.PrimitiveColumn.extend]
  let avoid := [``DLog.FiniteField.prefixCount, ``DLog.FiniteField.liftedSum,
    ``DLog.Recover.lift, ``DLog.Pipeline.rationalBox, ``DLog.Poisson.theta,
    ``DLog.PrimeTable.table, ``DLog.Auxiliary.candidates, ``DLog.Box.products,
    ``DLog.RationalProducts.products, ``DLog.ExactBall.rationalBall,
    ``DLog.GramLoop.choose, ``DLog.MatrixSearch.find, ``DLog.Canonical.select]
  let common := [``DLog.FiniteField.prefixCount, ``DLog.BallSearch.run,
    ``DLog.BallSearch.solveCounted, ``DLog.BallSearch.orderCounted, ``DLog.BallCRT.run,
    ``DLog.BallCRT.Query.recover, ``DLog.PrimeStream.Source.cofactors, ``DLog.AuxStream.negative,
    ``DLog.AuxStream.logarithm, ``DLog.BallPhase.prepare, ``DLog.BallFourier.rounded,
    ``DLog.RationalLLL.lll, ``DLog.ParityBasis.stage, ``DLog.ParityBuild.build,
    ``DLog.ParityTransfer.transfer, ``DLog.ParityTable.prepare, ``DLog.AdaptiveGap.prepare,
    ``DLog.AdaptiveTheta.theta, ``DLog.VoronoiDescent.query,
    ``DLog.ClosestShell.candidates, ``DLog.DuplicationTable.adaptiveSolve,
    ``DLog.DuplicationTable.evaluate, ``DLog.DuplicationTable.scaledExp]
  let rect := [``DLog.SquareTheta.evaluate, ``DLog.SquareShift.frequency,
    ``DLog.SquareApprox.approx, ``DLog.SquareSeries.gain]
  let pair := [``DLog.PairShellStream.extract, ``DLog.PairGram.Data.compute,
    ``DLog.PairSquares.factor, ``DLog.PairShellStream.counted,
    ``DLog.PairWeights.weight, ``DLog.PairRational.phase, ``DLog.PairRational.damping,
    ``DLog.PairStream.scan, ``DLog.PairStream.estimate, ``DLog.PairStream.nodes]
  let windows := [``DLog.ProductStream.sum, ``DLog.BallTheta.query, ``DLog.FastBall.raw,
    ``DLog.PairShellStream.counted]
  let linear := [``DLog.ProductStream.sum, ``DLog.LinearShellTheta.numerators,
    ``DLog.LinearShell.precision, ``DLog.LinearShell.integerOutput, ``DLog.FastLinear.nums]
  let slow := avoid.tail ++ [``DLog.BallLift.liftedSum, ``DLog.BallLift.counter,
    ``DLog.BallReference.direct, ``DLog.BallThetaReference.points,
    ``DLog.BallThetaReference.evaluator, ``DLog.PairReference.points,
    ``DLog.PairReference.evaluate, ``DLog.PairReference.evaluator,
    ``DLog.PairShellReference.solve, ``DLog.PairShellStream.reference]
  let short := [``DLog.ShortTheta.cachedCount, ``DLog.ShortTheta.usingTable, ``DLog.ShortTheta.cache,
    ``DLog.AdaptiveTheta.theta, ``DLog.ParityTable.prepare, ``DLog.ParityBuild.build,
    ``DLog.VoronoiDescent.query, ``DLog.DuplicationTable.adaptiveSolve, ``DLog.BallShared.residue,
    ``DLog.CRT.stream]
  let shortAvoid := slow ++ [``DLog.FiniteField.prefixCount, ``DLog.BallSearch.count]
  let mini := [``DLog.SmallField.run, ``DLog.SmallField.three, ``DLog.SmallField.finish,
    ``DLog.FiniteField.solve, ``DLog.FiniteField.bisect]
  let retained := [``DLog.StreamTransform.transform, ``DLog.StreamTransform.total,
    ``DLog.LeafCount.familyScanWith, ``DLog.Direct.changes, ``DLog.LeafProgram.leafWith,
    ``DLog.IntegralError.Leaf.output, ``DLog.IntegralError.Leaf.moments,
    ``ModularIntegral.computeTaylor, ``ModularIntegral.scan, ``ModularIntegral.tableRun,
    ``FacePaths.cube, ``DLog.AuxStream.negative, ``DLog.AuxStream.logarithm,
    ``DLog.FiniteField.bisect, ``DLog.Kannan.reduce, ``DLog.BallStream.fold]
  let fullBlocks := [``PrefixBlocks.BlockStream.algorithm, ``PrefixBlocks.BlockStream.buffer,
    ``PrefixBlocks.BlockStream.vector, ``PrefixBlocks.BlockStream.outer,
    ``PrefixBlocks.BlockStream.inner, ``PrefixBlocks.BlockStream.scalar]
  let noTables := avoid ++ [``DLog.FastPair.solve, ``DLog.Stream.solve,
    ``DLog.DuplicationTable.adaptiveSolve, ``DLog.ParityTable.prepare,
    ``DLog.ContinuousSolver.estimate, ``DLog.FiniteTransform.answer,
    ``DLog.UniformTail.gridBox, ``DLog.LeafCount.value, ``PrefixBlocks.reference,
    ``PrefixBlocks.Input.digitSum, ``PrefixBlocks.Input.count, ``PrefixBlocks.Input.prepared,
    ``PrefixBlocks.Input.algorithm, ``ModularIntegral.integrate]
  let moments := [``DLog.MomentTransform.transform, ``DLog.MomentTransform.total,
    ``DLog.LeafCount.familyScanWith, ``DLog.Direct.changes, ``DLog.LeafProgram.leafWith,
    ``DLog.LeafProgram.adaptive, ``DLog.IntegralError.Leaf.adaptiveDegree,
    ``DLog.MomentTable.compute, ``DLog.MomentTable.readRows, ``DLog.MomentDenominator.axisDen,
    ``DLog.MomentSplit.split, ``DLog.MomentSplit.join, ``DLog.MomentDenominator.coefficientDen,
    ``DLog.MomentTable.guardBits, ``ModularIntegral.scan, ``ModularIntegral.tableRun,
    ``FacePaths.cube, ``DLog.AuxStream.negative, ``DLog.AuxStream.logarithm,
    ``DLog.FiniteField.bisect, ``DLog.Kannan.reduce, ``DLog.BallStream.fold]
  let noUniform := noTables ++ [``DLog.StreamTransform.transform, ``ModularIntegral.computeTaylor,
    ``DLog.MomentTable.valueAt, ``DLog.IntegralError.Leaf.moments]
  for (start, expected, excluded) in [
      (``DLog.MomentTransform.solve, moments ++ fullBlocks, noUniform),
      (``DLog.MomentTransform.prime, moments ++ [``DLog.PrimeStream.solve,
        ``DLog.PrimeStream.Source.cofactors, ``DLog.AuxStream.prepare], noUniform),
      (``DLog.DiscreteLog.solve, retained ++ fullBlocks, noTables),
      (``DLog.StreamTransform.solve, retained ++ [``DLog.PrimeStream.solve,
        ``DLog.PrimeStream.Source.cofactors, ``DLog.AuxStream.prepare], noTables),
      (``DLog.Stream.solve, base, avoid),
      (``DLog.FastBall.solve, common ++ windows, slow),
      (``DLog.FastLinear.solve, common ++ rect ++ linear, slow),
      (``DLog.FastPair.solve, common ++ rect ++ pair, slow),
      (``DLog.ShortTheta.run, short, shortAvoid),
      (``DLog.SmallField.solve, mini ++ short, shortAvoid)] do
    let mut seen : NameSet := ({} : NameSet).insert start
    let mut todo := [start]
    for _ in [:lib.toList.length+1] do
      let name :: pending := todo | break
      todo := pending
      let some info := env.find? name | throwError "missing declaration {name}"
      if info.isTheorem then continue
      let mut refs := info.type.getUsedConstants
      if let some val := info.value? true then
        refs := refs ++ val.getUsedConstants
      for next in refs do
        if lib.contains next && !seen.contains next then
          seen := seen.insert next
          todo := next :: todo
    unless todo.isEmpty do throwError "incomplete dependency scan"
    for name in expected do
      unless seen.contains name do throwError "missing required stage {name}"
    for name in excluded do
      if seen.contains name then throwError "unexpected reference to {name}"
    logInfo m!"{start} uses {seen.toList.length} library declarations. Checked {expected.length} required and {excluded.length} excluded dependencies."
