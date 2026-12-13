import DLog.BallWindowCore

/-!
# From the filter window to interpolation on the outer integer ball

The exact interval indicator is replaced only in the filter coordinates.
The same complex window is used for every shell and every sample. Its error
is charged once, after extracting the sum of the low shells.
-/

namespace DLog.BallWindow

open Finset
open DLog.BallPhase (Task)
open DLog.IntegerBall (ball)
open DLog.BallInterpolation (Index)

variable {T : Task}

noncomputable section

/-- Tensor indicator of the original integer box. -/
def indicator (T : Task) : (Fin T.d → ℤ) → ℂ :=
  Sparse.tensor (X := fun _ : Fin T.d => ℤ)
    (fun i => Sparse.indicator (Boundary.interval (T.z i) (T.L i)))

theorem indicator_mass (T : Task) :
    Sparse.L1Bound (indicator T) (T.filterBox.card : ℝ) := by
  let I := fun i => Boundary.interval (T.z i) (T.L i)
  have h := Sparse.l1Bound_tensor (X := fun _ : Fin T.d => ℤ)
    (fun i => Sparse.indicator (I i)) (fun i => ((I i).card : ℝ))
    (fun i => Sparse.indicator_bound (I i))
  rw [T.filterBox_eq, Fintype.card_piFinset, Nat.cast_prod]
  exact h

/-- The single-box error uses `d ≤ b` and the actual box volume `≤ 2^b`. -/
theorem window_l1_error (h : Good T) :
    Sparse.L1Bound (fun y => indicator T y - window T y) ((1 / 2 : ℝ) ^ (29 * T.b)) := by
  let I := fun i => Boundary.interval (T.z i) (T.L i)
  have hm : 2 ≤ Box.basePrecision T.b := le_trans (by decide) (Box.precision_pos h.bits4)
  have herr := Sparse.integer_box_bound hm h.cutoff_pos h.cutoff_gt I (Box.approx T.b T.z T.L)
    (fun i j _ => Box.coordinate h.bits4 T.z T.L h.lengths h.maxLength i j)
    (fun _ => 1) (by simp)
  have hel : (∏ i, ((I i).card : ℝ)) ≤ (2 : ℝ) ^ T.b := by
    simp only [I, Boundary.card_interval]
    exact_mod_cast h.volume
  have hd : (4 : ℝ) ^ T.d ≤ (2 : ℝ) ^ (2 * T.b) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h.digits_le)
  refine Sparse.l1Bound_iff_tsum.mpr ⟨herr.1, herr.2.1.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hd hel
      (prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (32 * T.b))).trans ?_
  rw [← pow_add]
  exact BallInterpolation.scale_binary (by omega)

/-- This form keeps the volume separate for use with sharper input bounds. -/
theorem window_mass_volume (h : Good T) :
    Sparse.L1Bound (window T) (T.filterBox.card + (1 / 2 : ℝ) ^ (29 * T.b)) := by
  simpa only [sub_sub_cancel] using (indicator_mass T).sub (window_l1_error h)

theorem window_mass (h : Good T) : Sparse.L1Bound (window T) ((2 : ℝ) ^ (T.b + 1)) := by
  have hc : (T.filterBox.card : ℝ) ≤ 2 ^ T.b := by exact_mod_cast h.box
  have he : (1 / 2 : ℝ) ^ (29 * T.b) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine (window_mass_volume h).mono ?_
  rw [pow_succ, mul_two]
  exact add_le_add hc (he.trans (one_le_pow₀ (by norm_num)))

theorem slice_le (h : Good T) (x : Fin T.k → ℤ) : ‖slice T x‖ ≤ (2 : ℝ) ^ (T.b + 1) := by
  have hm := (window_mass h).weight (phase T x) (fun y => (phase_norm T x y).le)
  exact (norm_tsum_le_tsum_norm hm.summable_norm).trans hm.tsum_norm_le

theorem slice_error (h : Good T) (x : Fin T.k → ℤ) :
    ‖slice T x - ∑ y ∈ T.filterBox, phase T x y‖ ≤ (1 / 2 : ℝ) ^ (29 * T.b) := by
  have he := ((indicator_mass T).phase_error (window_l1_error h) (phase T x)
    (fun y => (phase_norm T x y).le)).2.2
  rw [norm_sub_rev, T.filterBox_eq, ← Sparse.box_sum_eq]
  exact he

theorem target_eq (T : Task) :
    T.target = ∑ x ∈ ball T.k T.N, ∑ y ∈ T.filterBox, phase T x y := by
  rw [T.filterBox_eq]
  exact T.target_eq_phase

/-- At the point one, the low shells give the smoothed ball sum. The bound
comes from summing `2^(-29 b)` over at most `2^b` outer vectors. -/
theorem window_error (h : Good T) :
    ‖(∑ s ∈ range (T.N + 1), coeff T s) - T.target‖ ≤ (1 / 2 : ℝ) ^ (28 * T.b) := by
  rw [show (∑ s ∈ range (T.N + 1), coeff T s) = ∑ x ∈ ball T.k T.N, slice T x from
    ShellCount.sum_shells _ _, target_eq, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun x _ => slice_error h x)).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.lattice :
    ((ball T.k T.N).card : ℝ) ≤ 2 ^ T.b) (by positivity)).trans
    (BallInterpolation.scale_binary (by omega))

private theorem double_add_one_le_pow {b : ℕ} (hb : 4 ≤ b) : 2 * b + 1 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    omega

theorem Good.shell_factor (h : Good T) : 2 * (T.k : ℝ) + 1 ≤ 2 ^ T.b := by
  have he : 2 * T.k + 1 ≤ 2 ^ T.b :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h.dim_le) _).trans
      (double_add_one_le_pow h.bits4)
  exact_mod_cast he

/-- Growth forward from any reference ball, using shell counts with one
signed coordinate correction per unit of squared-radius growth. -/
theorem coeff_growth (h : Good T) {N : ℕ} (hc : (ball T.k N).card ≤ 2 ^ T.b) (j : ℕ) :
    ‖coeff T (N + j)‖ ≤ (2 : ℝ) ^ (2 * T.b + 1 + T.b * j) := by
  have hs := ShellCount.norm_shell_sum_le hc j (slice T)
    (by positivity : 0 ≤ (2 : ℝ) ^ (T.b + 1)) (fun x _ => slice_le h x)
  push_cast at hs
  refine hs.trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.shell_factor j)
    (by positivity : 0 ≤ (2 : ℝ) ^ T.b * 2 ^ (T.b + 1))).trans_eq ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Pointwise shell estimate required by the interpolation remainder. -/
theorem coeff_le (h : Good T) (s : ℕ) :
    ‖coeff T s‖ ≤ (2 : ℝ) ^ (T.b + 1 + 2 * T.b * (s + 1)) := by
  have hsub : ball T.k 0 ⊆ ball T.k T.N := fun _ hx =>
    IntegerBall.mem_ball.mpr ((IntegerBall.mem_ball.mp hx).trans (Nat.zero_le _))
  have h0 := coeff_growth h ((card_le_card hsub).trans h.lattice) s
  rw [zero_add] at h0
  exact h0.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))

/-- Every point in the low shells contributes once to this total. -/
theorem coeff_mass (h : Good T) :
    ∑ s ∈ range (T.N + 1), ‖coeff T s‖ ≤ (2 : ℝ) ^ (2 * T.b + 1) := by
  have hs := ShellCount.sum_norm_shells_le h.lattice (slice T)
    (by positivity : 0 ≤ (2 : ℝ) ^ (T.b + 1)) (fun x _ => slice_le h x)
  push_cast at hs
  refine hs.trans_eq ?_
  rw [← pow_add]
  congr 1
  omega

/-- All divisions in the rational interpolation step use nonzero denominators. -/
theorem denominator_ne_zero {x : Index T.N → ℚ}
    (hn : ∀ j, |BallInterpolation.node T.N (shift T) j - (x j : ℝ)| ≤ (1 / 2 : ℝ) ^ work T)
    {i j : Index T.N} (hij : i ≠ j) : x i - x j ≠ 0 :=
  BallInterpolation.denominator_ne_zero (b := T.b) (shift_pos T) le_rfl hn hij

/-- The shifted nodes, coefficient estimates and fixed window together leave
only the accuracy of the rational nodes and their complex samples as hypotheses. -/
theorem output_close (h : Good T) {x : Index T.N → ℚ} {v : Index T.N → ℚ × ℚ}
    (hn : ∀ j, |BallInterpolation.node T.N (shift T) j - (x j : ℝ)| ≤ (1 / 2 : ℝ) ^ work T)
    (hv : ∀ j, ‖BallInterpolation.value (v j) - sample T j‖ ≤ (1 / 2 : ℝ) ^ work T) :
    ‖BallInterpolation.value (BallInterpolation.output T.b x v) - T.target‖ <
      (1 / 2 : ℝ) ^ (20 * T.b) :=
  BallInterpolation.output_error_lt h.bits (shift_pos T) (shift_sufficient T) le_rfl
    (coeff_le h) (coeff_mass h) hn hv (window_error h)

end

abbrev Nodes := (T : Task) → Index T.N → ℚ
abbrev Values := (T : Task) → Index T.N → ℚ × ℚ

/-- Executable Lagrange interpolation and dyadic rounding of the two components. -/
def evaluator (x : Nodes) (v : Values) : BallFourier.Evaluator :=
  fun T => BallInterpolation.output T.b (x T) (v T)

structure Samples (x : Nodes) (v : Values) (T : Task) : Prop where
  nodes : ∀ j, |BallInterpolation.node T.N (shift T) j - (x T j : ℝ)| ≤ (1 / 2 : ℝ) ^ work T
  values : ∀ j, ‖BallInterpolation.value (v T j) - sample T j‖ ≤ (1 / 2 : ℝ) ^ work T

theorem close (h : Good T) {x : Nodes} {v : Values} (hs : Samples x v T) :
    BallFourier.Close (BallFourier.interpret (evaluator x v)) T :=
  (output_close h hs.nodes hs.values).le

/-! ## Numeric hypotheses on the actual requests -/

variable {p d r : ℕ} {g h : (ZMod p)ˣ}

/-- The branch using a nontrivial outer radix excludes very small bit lengths. -/
theorem bits_of_branch {n : ℕ} (hb : 2 ≤ BallSearch.ballBase n) : 9 ≤ n := by
  have he : 0 < BallSearch.baseBits n := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    simp [BallSearch.ballBase, hz] at hb
  unfold BallSearch.baseBits at he
  have hd : 7 * BallSearch.axes n ≤ n - 2 :=
    (Nat.le_div_iff_mul_le (BallSearch.axes_pos _)).mp (by omega)
  have ha := BallSearch.axes_pos n
  omega

/-- Only active digit boxes, selected auxiliary primes and indices actually
used by the transform are included. -/
def Requested (g h : (ZMod p)ˣ) (d : ℕ) (T : Task) : Prop :=
  ∃ Q : BallCRT.Query p, BallCRT.Needed g h d Q ∧
    ∃ r ∈ Q.primes, ∃ j ∈ BallPhase.active p Q.d, ∃ t ∈ range (r - 1),
      T = BallFourier.input Q r j t

theorem input_good [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    {Q : BallCRT.Query p} (hQ : BallCRT.Needed g h d Q) (hr : r ∈ Q.primes)
    {j : Fin Q.d} (hj : j ∈ BallPhase.active p Q.d) (t : ℕ) :
    Good (BallFourier.input Q r j t) := by
  have hrp := (Q.prime_spec hr).1
  let _ : Fact r.Prime := ⟨hrp⟩
  have hl := Nat.clog_pos (by decide : 1 < 2) hrp.one_lt
  have hbr : 2 ≤ BallSearch.ballBase (Nat.clog 2 p) := hQ.radix_eq ▸ hQ.branch
  have hn := bits_of_branch hbr
  have hk := hQ.dim_lt
  rw [hQ.axes_eq] at hk
  have haxis := BallSearch.axes_le (show 0 < Nat.clog 2 p by omega)
  refine ⟨BallPhase.Data.task_valid Q (BallPhase.prepare Q r)
    (hQ.fits hd) hQ.dim_pos hQ.radius_pos hj t, ?_, ?_, ?_⟩
  · change 4 ≤ Nat.clog 2 p + Nat.clog 2 r
    omega
  · change Q.k ≤ Nat.clog 2 p + Nat.clog 2 r
    omega
  · change Q.d ≤ Nat.clog 2 p + Nat.clog 2 r
    rw [hQ.digits_eq]
    omega

theorem Requested.good [Fact p.Prime] (hT : Requested g h d T) (hd : 0 < d)
    (hdn : d ≤ Nat.clog 2 p + 1) : Good T := by
  obtain ⟨Q, hQ, r, hr, j, hj, t, _, rfl⟩ := hT
  exact input_good hd hdn hQ hr hj t

theorem ball_digits_le (p : ℕ) :
    BallLimit.digits (Nat.clog 2 p) ≤ Nat.clog 2 p + 1 := by
  unfold BallLimit.digits Cost.dimension
  exact (min_le_left _ _).trans (Nat.le_succ _)

theorem pair_digits_le (p : ℕ) :
    PairLimit.digits (Nat.clog 2 p) ≤ Nat.clog 2 p + 1 :=
  (PairLimit.digits_round _).2.trans (Nat.add_le_add_right (min_le_left _ _) _)

variable {x : Nodes} {v : Values}

/-- No separate coefficient, summability, dimension or interpolation assumptions
are needed by Fourier inversion. The two rational error bounds are local. -/
theorem accurate [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (hs : ∀ T, Requested g h d T → Samples x v T) :
    BallFourier.Accurate g h d (BallFourier.interpret (evaluator x v)) := by
  intro Q hQ r hr j hj t ht
  exact close (input_good hd hdn hQ hr hj t) (hs _ ⟨Q, hQ, r, hr, j, hj, t, ht, rfl⟩)

theorem solve_correct [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (hs : ∀ T, Requested g h d T → Samples x v T) :
    match BallFourier.solve g h d (evaluator x v) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solve_correct hd (accurate hd hdn hs)

theorem solveBall_correct [Fact p.Prime]
    (hs : ∀ T, Requested g h (BallLimit.digits (Nat.clog 2 p)) T → Samples x v T) :
    match BallFourier.solveBall g h (evaluator x v) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solveBall_correct
    (accurate (BallFourier.ball_digits_pos p) (ball_digits_le p) hs)

theorem solvePair_correct [Fact p.Prime]
    (hs : ∀ T, Requested g h (PairLimit.digits (Nat.clog 2 p)) T → Samples x v T) :
    match BallFourier.solvePair g h (evaluator x v) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solvePair_correct
    (accurate (BallFourier.pair_digits_pos p) (pair_digits_le p) hs)

end DLog.BallWindow
