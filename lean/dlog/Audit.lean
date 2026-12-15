import DLog

/-!
# Check transitive axiom dependencies of the entire DLog library

Run with `lake env lean -DwarningAsError=true Audit.lean` after `lake build`.
This is a check of proof dependencies, not a test of the Python implementation.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : Nat := 0
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`DLog).isPrefixOf modName do continue
    modules := modules + 1
    for info in data.constants do
      let name := info.name
      if let .axiomInfo _ := info then
        throwError "unexpected axiom {name}"
      let deps ← collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "declaration {name} depends on {dep}"
      total := total + 1
      if let .thmInfo _ := info then
        seen := seen + 1
  if seen == 0 then
    throwError "no theorems in namespace DLog"
  logInfo m!"Checked {modules} DLog modules, {total} declarations, {seen} theorems. No additional axioms."

-- Version 2. The per-module reports are in verification/PolynomialSpace.lean.
#print axioms DLog.DiscreteLog.main
#print axioms DLog.DiscreteLog.solve_correct
#print axioms DLog.DiscreteLog.coefficients
#print axioms DLog.DiscreteLog.count_correct
#print axioms DLog.StreamTransform.prime_main
#print axioms DLog.StreamTransform.solve_correct
#print axioms DLog.StreamTransform.transform_eq
#print axioms DLog.FiniteTransform.refines
#print axioms DLog.FiniteTransform.accumulator
#print axioms DLog.Resources.requests
#print axioms DLog.Resources.crt
#print axioms FaceHeight.main
#print axioms PrefixBlocks.BlockStream.algorithm_eq
#print axioms PrefixBlocks.FieldInput.canonical_supply
#print axioms ModularIntegral.computeTaylor_eq

-- Deferred scalar evaluation and centered mixed quadrature.
#print axioms DLog.MomentTable.compute_eq
#print axioms DLog.MomentTable.moments_eq
#print axioms DLog.MomentTable.row_size
#print axioms DLog.MomentTable.precision
#print axioms DLog.MomentDenominator.shared_clears
#print axioms DLog.MomentSplit.evaluate_eq
#print axioms DLog.MomentStorage.main
#print axioms DLog.MomentError.Mixed.error
#print axioms DLog.MomentTransform.refines
#print axioms DLog.MomentTransform.prime_correct
#print axioms DLog.MomentTransform.solve_eq
#print axioms DLog.MomentTransform.main

-- Prerequisites and earlier variants.
#print axioms DLog.Measured.main
#print axioms DLog.Measured.operations_le
#print axioms DLog.Measured.queries_eq
#print axioms DLog.Measured.queries_answer
#print axioms DLog.Measured.frequency_spec
#print axioms DLog.Measured.changes_le
#print axioms DLog.Measured.split_eq
#print axioms DLog.MeasuredReduction.proposal_eq
#print axioms DLog.MeasuredReduction.reduce_eq
#print axioms DLog.MeasuredShortest.search_eq
#print axioms DLog.ReductionSpec.localWork_le
#print axioms DLog.ReductionSpec.confirmation_identity
#print axioms DLog.ReductionSpec.reduce_correct
#print axioms DLog.ReductionSpec.improve_spec
#print axioms DLog.ReductionSpec.pair_contraction
#print axioms DLog.ReductionSpec.finish_spec
#print axioms DLog.RationalLLL.planar
#print axioms DLog.RationalLLL.initial
#print axioms DLog.RationalLLL.preserves
#print axioms DLog.RationalLLL.violation_drop
#print axioms DLog.RationalLLL.potential_ge_one
#print axioms DLog.Stream.solve_correct
#print axioms DLog.Stream.main
#print axioms DLog.Stream.solve_eq
#print axioms DLog.PrimeStream.solve_eq
#print axioms DLog.ProductStream.sum_eq
#print axioms DLog.BallStream.accumulate_eq
#print axioms DLog.Direct.solve
#print axioms DLog.Direct.solve_correct
#print axioms DLog.Direct.main
#print axioms DLog.Direct.changes_eq
#print axioms DLog.ExactReduction.reduced_spec
#print axioms DLog.ExactReduction.no_fallback
#print axioms DLog.Kannan.proposal_unit
#print axioms DLog.GramShortest.search_spec
#print axioms DLog.RationalLLL.sizeReduce_eq
#print axioms DLog.Solver.solve_correct
#print axioms DLog.Program.solve_correct
#print axioms DLog.Program.solve_eq
#print axioms DLog.Program.runWith_correct
#print axioms DLog.ProgramWork.solve
#print axioms DLog.ProgramWork.all_proposals
#print axioms DLog.ProgramWork.measuredFrequency_eq
#print axioms DLog.GramLoop.accepts_reduced
#print axioms DLog.GramLoop.certified_full
#print axioms DLog.Result.main
#print axioms DLog.Work.scalarTerms_rate
#print axioms DLog.SelectorAudit.across_selectors
#print axioms DLog.SelectorAudit.all_selectors
#print axioms DLog.HKZ.exists_reduction
#print axioms DLog.RationalFrame.error_lt
#print axioms DLog.RationalFrameSum.evaluate_eq
#print axioms DLog.LatticeRecovery.solve_correct
#print axioms DLog.Box.sum_error
#print axioms DLog.Triangular.partial_ordered_sets
#print axioms DLog.Segment.segment_bound
#print axioms DLog.QuasiNodes.nodes_le_of_test
#print axioms DLog.QuasiNodes.nodes_le_of_hkz
#print axioms DLog.QuasiNodes.bound_le
#print axioms DLog.KannanBound.ratio_failure_bound
#print axioms DLog.KannanBound.recurrence_bound
#print axioms DLog.KannanBound.bound_of_ratio_records
#print axioms DLog.Duplication.tagged_duplication
#print axioms DLog.Duplication.exists_minima
#print axioms DLog.Duplication.M_sq
#print axioms DLog.Duplication.M_mul_Z
#print axioms DLog.Duplication.w_le_one
#print axioms DLog.ShiftShell.counted_shells
#print axioms DLog.DuplicationError.local_error
#print axioms DLog.DuplicationError.Evaluation.Valid.dyadic
#print axioms DLog.VoronoiDescent.query_closest
#print axioms DLog.BallSearch.solveFromCounts_correct
#print axioms DLog.BallSearch.run_calls_eventually
#print axioms DLog.BallSearch.run_correct_bounded
#print axioms DLog.BallLift.run_correct
#print axioms DLog.BallInterpolation.output_error_lt
#print axioms DLog.BallLimit.of_le_run
#print axioms DLog.PairLimit.of_le_run
#print axioms DLog.Plackett.differential_identity
#print axioms DLog.Plackett.pair_Phi
#print axioms DLog.Plackett.pair_differences
#print axioms DLog.ShellCount.norm_shell_sum_le
#print axioms DLog.ShellCount.sum_norm_shells_le
#print axioms DLog.CauchyInterpolation.cauchy_error
#print axioms DLog.CauchyInterpolation.sum_norm_weight_le
#print axioms DLog.CauchyInterpolation.damping_error
#print axioms DLog.CauchyInterpolation.imaginary_error
#print axioms DLog.PairProducts.card_term_le
#print axioms DLog.PairPrimes.table_spec
#print axioms DLog.PairTrace.requests_spec
#print axioms DLog.PairWork.work_eventually
#print axioms DLog.PairWork.of_local_cost
#print axioms DLog.PairKernel.pair_quadrature
#print axioms DLog.AnalyticSums.H_error
#print axioms DLog.AnalyticSums.Ψ_error
#print axioms DLog.AnalyticSums.Ψ_real_samples_error
#print axioms DLog.DuplicationTail.M_le
#print axioms DLog.DuplicationTail.M_tail
#print axioms DLog.DuplicationTail.Z_tail
#print axioms DLog.BallCRT.run_correct
#print axioms DLog.BallFourier.solveBall_correct
#print axioms DLog.BallFourier.solvePair_correct
#print axioms DLog.PairBridge.correct_and_cost_of_paired
#print axioms DLog.ClosestShell.table_eq_nearest
#print axioms DLog.ClosestShell.delta_isMinimum
#print axioms DLog.PairSparse.H_sparse_error
#print axioms DLog.PairSparse.extrapolate_sparse
#print axioms DLog.BallTrace.solve_correct
#print axioms DLog.BallShared.solve_correct
#print axioms DLog.BallReference.solvePair_correct
#print axioms DLog.BallPair.total_bound
#print axioms DLog.BallShort.signed_count
#print axioms DLog.PairWeights.weight_cast
#print axioms DLog.PairWeights.total_weight_le
#print axioms DLog.PairWeights.level_mass_le
#print axioms DLog.PairWeights.expansion_error
#print axioms DLog.PairCombine.TaskData.error
#print axioms DLog.BallTheta.series_eq_theta
#print axioms DLog.BallTheta.eval_error
#print axioms DLog.BallWindowSolve.solveBall_of_correct
#print axioms DLog.BallThetaReference.solve_correct
#print axioms DLog.BallWindowTrace.solveBall_correct
#print axioms DLog.BallWindow.Requested.slots_le
#print axioms DLog.ShellMoment.interpolation_error
#print axioms DLog.LinearShell.integerOutput_error_lt
#print axioms DLog.LinearShellTheta.solve_correct
#print axioms DLog.PairRational.Table.value_estimate
#print axioms DLog.PairRational.correct_and_cost
#print axioms DLog.PairModes.sparseSum_expansion
#print axioms DLog.PairRules.conditions
#print axioms DLog.PairStream.estimate_eq
#print axioms DLog.PairStream.bound
#print axioms DLog.BallWindowWork.correct_and_cost
#print axioms DLog.PairBox.windows_error
#print axioms DLog.PairResult.frequency_bound
#print axioms DLog.PairResult.solve_correct
#print axioms DLog.PairResult.correct_and_cost
#print axioms DLog.PairShell.real_error
#print axioms DLog.PairShellResult.correct_and_cost
#print axioms DLog.PairShellResult.solve_correct
#print axioms DLog.DuplicationTable.factor_error
#print axioms DLog.DuplicationTable.unit_error
#print axioms DLog.DuplicationTable.evaluate_error
#print axioms DLog.DuplicationTable.depth_spec
#print axioms DLog.DuplicationTable.solve_error
#print axioms DLog.DuplicationTable.theta_error
#print axioms DLog.DuplicationTable.numerators_error
#print axioms DLog.DuplicationTable.exists_uniform_cover
#print axioms DLog.DuplicationTable.site_count
#print axioms DLog.DuplicationTable.edge_count
#print axioms DLog.DuplicationTable.totals_numerators
#print axioms DLog.DuplicationTable.layer_numerators
#print axioms DLog.ParityTransfer.covers_transfer
#print axioms DLog.ParityBuild.step_of_orthogonal
#print axioms DLog.ParityBasis.stage_end
#print axioms DLog.ParityBasis.det_eq
#print axioms DLog.ParityBasis.orthogonal
#print axioms DLog.ParityBound.bound_sq
#print axioms DLog.ParityBound.bound
#print axioms DLog.ParityBuild.build_covers
#print axioms DLog.ParityBuild.queryCount_eq
#print axioms DLog.ParityBuild.queryCount_le_exp
#print axioms DLog.ParityBuild.scanCount_le_exp
#print axioms DLog.ParityBuild.scanCount_eq
#print axioms DLog.ParityTable.covers
#print axioms DLog.ParityTable.theta_correct
#print axioms DLog.PairGram.completed_node
#print axioms DLog.PairGram.offset_node_bounds
#print axioms DLog.PairGram.posDef
#print axioms DLog.PairGram.lower_strong
#print axioms DLog.PairGramInput.bounds
#print axioms DLog.PairGramInput.represents
#print axioms DLog.PairPoisson.joint_theta
#print axioms DLog.PairNode.initial_eq
#print axioms DLog.PairFactor.sample_error
#print axioms DLog.PairSquares.factor_eq
#print axioms DLog.PairReference.correct
#print axioms DLog.PairShellNode.target_eq
#print axioms DLog.PairShellNode.theta_bound
#print axioms DLog.PairShellNode.solve_correct
#print axioms DLog.PairShellBudget.precision_le
#print axioms DLog.PairShellStream.task_count
#print axioms DLog.PairShellTrace.price_eventually
#print axioms DLog.PairShellStream.correct_and_cost
#print axioms DLog.PairShellStream.reference_correct
#print axioms DLog.SquareApprox.upperRoot_bounds
#print axioms DLog.SquareApprox.bounds
#print axioms DLog.SquareShift.energy_eq
#print axioms DLog.SquareShift.angle_eq
#print axioms DLog.SquareStability.perturb_eps
#print axioms DLog.SquareSeries.norm_lattice
#print axioms DLog.SquareTheta.evaluate_error
#print axioms DLog.SquareTheta.correct
#print axioms DLog.FastBall.solve_correct
#print axioms DLog.FastBall.main
#print axioms DLog.FastLinear.solve_correct
#print axioms DLog.FastPair.evaluator_correct
#print axioms DLog.FastPair.run_eq
#print axioms DLog.FastPair.solve_eq_none_iff
#print axioms DLog.FastPair.solve_eq_some_iff
#print axioms DLog.FastPair.solve_correct
#print axioms DLog.FastPair.main
#print axioms DLog.AdaptiveMass.mass_le
#print axioms DLog.AdaptiveGap.gap
#print axioms DLog.AdaptiveGap.sources_eq
#print axioms DLog.DuplicationTable.adaptiveSolve_error
#print axioms DLog.AdaptiveTheta.comparison
#print axioms DLog.AdaptiveTheta.theta_correct
#print axioms DLog.PairRows.factor_entry_bound
#print axioms DLog.PairRows.uniform
#print axioms DLog.PairPayload.request_payload
#print axioms DLog.PairPayload.price_eventually
#print axioms DLog.ParityReducedHeight.bound
#print axioms DLog.ParityReducedHeight.matrix_bound
#print axioms DLog.ParityReducedHeight.inverse_bound
#print axioms DLog.ParityHeight.bound
#print axioms DLog.ShortTheta.close
#print axioms DLog.ShortTheta.signed_residues
#print axioms DLog.ShortTheta.run_eq
#print axioms DLog.SquareBits.geometry
#print axioms DLog.AdaptiveBits.combined
#print axioms DLog.SquarePower.uniform
#print axioms DLog.SquareRequest.event
#print axioms DLog.ParityCost.scans_le
#print axioms DLog.TableCost.local_bounds
#print axioms DLog.TableCost.price_le
#print axioms DLog.PairCost.price_eventually
#print axioms DLog.SquareStorage.uniform
#print axioms DLog.SquareStorage.edges_le
#print axioms DLog.SquareSources.candidate_bounds
#print axioms DLog.SquareSources.uniform
#print axioms DLog.SmallField.lift_le
#print axioms DLog.SmallField.gap
#print axioms DLog.SmallField.three_prefix
#print axioms DLog.SmallField.run_count
#print axioms DLog.SmallField.prefix_eq
#print axioms DLog.SmallField.solve_correct
