import DLog.BallWindowSolve

/-!
# Further bounds at the interpolation interface

The coefficient estimates also give absolute convergence on the entire
open unit disk. For an actual request the strict cardinality bounds relative
to the original prime permit estimates in the original bit length. Finally,
the integer precision passed to the lattice evaluator is polynomial in the
squared radius and the task bit length.
-/

namespace DLog.BallWindow

open Finset
open DLog.BallPhase (Task)
open DLog.IntegerBall (ball)

variable {p d : ℕ} {g h : (ZMod p)ˣ} {T : Task}

/-- Each vector in a shell has its coordinates in a centered finite interval. -/
theorem shell_card_poly (k s : ℕ) :
    ((ShellCount.shell k s).card : ℝ) ≤ (2 * Real.sqrt s + 1) ^ k := by
  have hb : (ball k s).card ≤ (2 * Nat.sqrt s + 1) ^ k := by
    rw [IntegerBall.ball]
    refine (card_filter_le _ _).trans_eq ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      ExactBall.integerInterval_eq, Int.card_Icc]
    congr 1
    omega
  have hs : (ShellCount.shell k s).card ≤ (2 * Nat.sqrt s + 1) ^ k :=
    (card_filter_le ..).trans hb
  have hl : (Nat.sqrt s : ℝ) ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' s)
  calc
    _ ≤ (2 * (Nat.sqrt s : ℝ) + 1) ^ k := by exact_mod_cast hs
    _ ≤ _ := by gcongr

theorem coeff_poly_of_mass {W : ℝ} (hw : 0 ≤ W) (hm : Sparse.L1Bound (window T) W)
    (s : ℕ) : ‖coeff T s‖ ≤ W * (2 * Real.sqrt s + 1) ^ T.k := by
  have hs (x : Fin T.k → ℤ) : ‖slice T x‖ ≤ W := by
    have h := hm.weight (phase T x) (fun y => (phase_norm T x y).le)
    exact (norm_tsum_le_tsum_norm h.summable_norm).trans h.tsum_norm_le
  refine (norm_sum_le (ShellCount.shell T.k s) (slice T)).trans ?_
  refine (sum_le_card_nsmul _ _ W (fun x _ => hs x)).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (shell_card_poly T.k s) hw

theorem coeff_poly (h : Good T) (s : ℕ) :
    ‖coeff T s‖ ≤ (2 : ℝ) ^ (T.b + 1) * (2 * Real.sqrt s + 1) ^ T.k :=
  coeff_poly_of_mass (by positivity) (window_mass h) s

private theorem sqrt_poly_majorant (s k : ℕ) :
    (2 * Real.sqrt s + 1) ^ k ≤ (3 : ℝ) ^ k * (1 + (s : ℝ) ^ k) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add, one_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (by positivity))
  have h₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hsqrt : Real.sqrt s ≤ s :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  calc
    _ ≤ (3 * (s : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left zero_le_one

/-- Absolute convergence holds for every complex argument of modulus below one. -/
theorem series_summable (h : Good T) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun s : ℕ => ‖coeff T s * z ^ s‖) := by
  have hz' : ‖‖z‖‖ < 1 := by simpa using hz
  have hs := (summable_geometric_of_lt_one (norm_nonneg z) hz).add
    (summable_pow_mul_geometric_of_norm_lt_one T.k hz')
  have hsum := hs.mul_left ((2 : ℝ) ^ (T.b + 1) * 3 ^ T.k)
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_)
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (2 : ℝ) ^ (T.b + 1) * (3 ^ T.k * (1 + (s : ℝ) ^ T.k)) * ‖z‖ ^ s :=
      mul_le_mul_of_nonneg_right ((coeff_poly h s).trans
        (mul_le_mul_of_nonneg_left (sqrt_poly_majorant s T.k) (by positivity))) (by positivity)
    _ = _ := by ring

/-- Strict bounds from the actual outer ball and active quotient block. -/
theorem Requested.sizes [Fact p.Prime] (ht : Requested g h d T) (hd : 0 < d) :
    (ball T.k T.N).card < p ∧ T.filterBox.card < p ∧ Nat.clog 2 p ≤ T.b := by
  obtain ⟨Q, hQ, r, hr, j, _, t, _, rfl⟩ := ht
  have hf := hQ.fits hd
  refine ⟨hf.card, ?_, Nat.le_add_right _ _⟩
  rw [BallFourier.input, BallPhase.Data.card_filterBox]
  exact (BallPhase.card_ys hf.digits j).trans_lt
    (Nat.sub_lt (Fact.out : p.Prime).pos (by decide))

/-- The strict interval volume bound leaves room for one unit of window error. -/
theorem Requested.mass [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) : Sparse.L1Bound (window T) p := by
  have hvol := (ht.sizes hd).2.1
  refine (window_mass_volume (ht.good hd hdn)).mono ?_
  exact (add_le_add le_rfl (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) (n := 29 * T.b))).trans (by exact_mod_cast Nat.succ_le_of_lt hvol)

theorem Requested.coeff_poly [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) (s : ℕ) :
    ‖coeff T s‖ ≤ (p : ℝ) * (2 * Real.sqrt s + 1) ^ T.k :=
  coeff_poly_of_mass (Nat.cast_nonneg _) (ht.mass hd hdn) s

theorem Requested.slice_le [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) (x : Fin T.k → ℤ) :
    ‖slice T x‖ ≤ (p : ℝ) := by
  have hm := (ht.mass hd hdn).weight (phase T x) (fun y => (phase_norm T x y).le)
  exact (norm_tsum_le_tsum_norm hm.summable_norm).trans hm.tsum_norm_le

theorem Requested.coeff_mass [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) :
    ∑ s ∈ range (T.N + 1), ‖coeff T s‖ ≤ (p : ℝ) ^ 2 := by
  rw [sq]
  exact ShellCount.sum_norm_shells_le (ht.sizes hd).1.le (slice T) (Nat.cast_nonneg p)
    (fun x _ => ht.slice_le hd hdn x)

theorem Requested.coeff_tail [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) (j : ℕ) :
    ‖coeff T (T.N + j)‖ ≤ (2 : ℝ) ^ (2 * T.b + T.b * j) := by
  have hs := ShellCount.norm_shell_sum_le (ht.sizes hd).1.le j (slice T) (Nat.cast_nonneg p)
    (fun x _ => ht.slice_le hd hdn x)
  have hp : (p : ℝ) ≤ 2 ^ T.b := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) p).trans
      (Nat.pow_le_pow_right (by decide) (ht.sizes hd).2.2)
  refine hs.trans ?_
  rw [pow_add, two_mul T.b, pow_add, pow_mul]
  exact mul_le_mul (mul_le_mul hp hp (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) (ht.good hd hdn).shell_factor _) (by positivity)
    (by positivity)

/-- A cubic bound uniform in the squared radius and the task precision. -/
theorem work_poly (T : Task) : work T ≤ 1024 * (T.N + T.b + 1) ^ 3 := by
  have hsum : shift T + T.N ≤ 4 * (T.N + T.b + 1) := by
    have := shift_le T
    omega
  calc
    _ ≤ 64 * (T.N + T.b + 1) * (4 * (T.N + T.b + 1)) ^ 2 :=
      (work_le T).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _))
    _ = _ := by ring

/-- The extra precision charged to each individual lattice call remains cubic. -/
theorem guardBits_poly (h : Good T) :
    BallTheta.guardBits T ≤ 2 ^ 18 * (T.N + T.b + 1) ^ 3 := by
  let u := T.N + T.b + 1
  have hp : 0 < u := Nat.succ_pos _
  have hbits := Precision.bits_le_sq (show T.d ≤ 2 * T.b by have := h.digits_le; omega)
  have hl : Precision.bits T.b T.d ≤ 16384 * u ^ 3 := by
    calc
      _ ≤ (128 * u) ^ 2 := hbits.trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (show T.b + 1 ≤ u by unfold u; omega)) _)
      _ = 16384 * u ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have hw : work T ≤ 1024 * u ^ 3 := work_poly T
  have hu : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ hp
  change work T + 8 * Precision.bits T.b T.d + 8 ≤ 2 ^ 18 * u ^ 3
  omega

open DLog.BallSearch (axes ballBase)

/-- The number of interpolation nodes never exceeds the original prime. -/
theorem Requested.nodes_le [Fact p.Prime] (ht : Requested g h d T) :
    T.N + 1 ≤ p := by
  obtain ⟨Q, hQ, r, _, j, _, t, _, rfl⟩ := ht
  have ha : 2 ≤ Q.a := (Nat.succ_le_succ hQ.dim_pos).trans hQ.dim_lt
  have hb : 0 < Q.B := lt_of_lt_of_le (by decide) hQ.branch
  have hgap : (64 * Q.B) ^ Q.a < p := by
    rw [hQ.radix_eq, hQ.axes_eq]
    exact BallSearch.ballBase_safe (Fact.out : p.Prime).one_lt (hQ.radix_eq ▸ hQ.branch)
  change Q.N < p
  refine hQ.radius_le.trans_lt (lt_of_le_of_lt ?_ hgap)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 64) _)) (Nat.pow_le_pow_right hb ha)

/-- The radius is charged to the outer dimension in the operation bound. -/
theorem Requested.radius_le (ht : Requested g h d T) :
    T.N ≤ 2 ^ (3 * axes (Nat.clog 2 p)) := by
  obtain ⟨Q, hQ, r, _, j, _, t, _, rfl⟩ := ht
  refine hQ.radius_le.trans ?_
  rw [hQ.axes_eq, hQ.radix_eq]
  exact BallSearch.radius_sq_le _

private theorem sum_binary {x y k : ℕ} (hx : x ≤ 2 ^ k) (hy : y ≤ 2 ^ k) :
    x + y ≤ 2 ^ (k + 1) := by
  rw [pow_succ]
  omega

private theorem height_exponential {n k d W Y : ℕ}
    (hk : k ≤ n) (hd : d ≤ n + 1) (hw : W ≤ 2 ^ (2 * n)) (hy : Y ≤ 2 ^ n) :
    BallLift.height n k d W Y ≤ 2 ^ (6 * n + 3) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have h₁ : 2 * k * d * W * Y ≤ 2 ^ (5 * n + 1) := by
    calc
      _ ≤ 2 * 2 ^ n * 2 ^ n * 2 ^ (2 * n) * 2 ^ n :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (hk.trans hn.le)) (hd.trans hn)) hw) hy
      _ = _ := by rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h₂ : d * Y ≤ 2 ^ (5 * n + 1) := by
    refine (Nat.mul_le_mul (hd.trans hn) hy).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : n * (2 * k * d * W * Y + d * Y) ≤ 2 ^ (6 * n + 2) := by
    refine (Nat.mul_le_mul hn.le (sum_binary h₁ h₂)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  have h₄ : 1 + 2 * n ≤ 2 ^ (6 * n + 2) := by
    apply le_trans (b := 2 ^ (n + 1))
    · rw [pow_succ]; omega
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  exact sum_binary h₄ h₃

/-- A bound on the bit length of each actual CRT height. -/
theorem height_le {Q : BallCRT.Query p} (hQ : BallCRT.Needed g h d Q)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) :
    Q.height ≤ 2 ^ (6 * Nat.clog 2 p + 3) := by
  have hn := bits_of_branch (show 2 ≤ ballBase (Nat.clog 2 p) from hQ.radix_eq ▸ hQ.branch)
  have ha := BallSearch.axes_le (show 0 < Nat.clog 2 p by omega)
  have hk := hQ.dim_lt
  rw [hQ.axes_eq] at hk
  apply height_exponential (hk.le.trans ha) (hQ.digits_eq ▸ hdn)
  · rw [BallCRT.Query.W, hQ.axes_eq, hQ.radix_eq]
    exact (BallSearch.width_le _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ha))
  · rw [BallCRT.Query.Y, FiniteField.radix, hQ.digits_eq]
    exact Nat.pow_le_pow_right (by decide)
      ((ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left _ hd))

/-- Both the input and auxiliary bit lengths are linear in the input bit length. -/
theorem Requested.bits_le (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) : T.b ≤ 10 * Nat.clog 2 p := by
  obtain ⟨Q, hQ, r, hr, j, _, t, _, rfl⟩ := ht
  let n := Nat.clog 2 p
  have hn : 9 ≤ n := bits_of_branch (hQ.radix_eq ▸ hQ.branch)
  have hh := height_le hQ hd hdn
  have hlog : Nat.clog 2 Q.height ≤ 6 * n + 3 := Nat.clog_le_of_le_pow hh
  have hmul : 28 * (Nat.clog 2 Q.height + 4) ≤ 2 ^ 9 * 2 ^ n := by
    have h : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hr' : r ≤ 2 ^ (9 * n) := by
    refine (hQ.prime_le hr).trans ((Nat.mul_le_mul hmul hh).trans ?_)
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n at *; omega)
  have hrlog : Nat.clog 2 r ≤ 9 * n := Nat.clog_le_of_le_pow hr'
  change n + Nat.clog 2 r ≤ 10 * n
  omega

/-- The precision of each individual lattice evaluation is at most exponential
in the outer dimension, independently of the auxiliary prime and frequency. -/
theorem Requested.guardBits_le [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1) :
    BallTheta.guardBits T ≤ 2 ^ (9 * axes (Nat.clog 2 p) + 30) := by
  let n := Nat.clog 2 p
  let a := axes n
  have hn : n ≤ 2 ^ (3 * a) := by
    refine (BallSearch.axes_lower n).trans ((Nat.pow_le_pow_left
      (Nat.lt_two_pow_self.le : a ≤ 2 ^ a) _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : T.N + T.b + 1 ≤ 2 ^ (3 * a + 4) := by
    have hN : T.N ≤ 2 ^ (3 * a) := ht.radius_le
    have hb : T.b ≤ 10 * n := ht.bits_le hd hdn
    have he : 0 < 2 ^ (3 * a) := by positivity
    rw [pow_add]
    omega
  refine (guardBits_poly (ht.good hd hdn)).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)).trans_eq ?_)
  rw [← pow_mul, ← pow_add]
  change 2 ^ (18 + (3 * a + 4) * 3) = 2 ^ (9 * a + 30)
  congr 1
  omega

/-- The single-coordinate choice contributes at most three outer dimensions. -/
theorem ball_digits_le_axes {n : ℕ} (hn : 2 ≤ n) :
    BallLimit.digits n ≤ 3 * axes n := by
  have hs : BallLimit.digits n ^ 2 ≤ 8 * n :=
    (Nat.le_mul_of_pos_right _ (Cost.clog_bounds hn).1).trans
      (Cost.dimension_square_bounds hn (by decide : 3 ≤ 4) (by decide)).2
  by_contra! he
  nlinarith [Nat.pow_le_pow_left he.le 2, BallSearch.axes_lower n]

/-- The lattice dimension is the sum of the remaining rank and filter digits. -/
theorem Requested.dimension_le (ht : Requested g h d T) :
    T.k + T.d < axes (Nat.clog 2 p) + d := by
  obtain ⟨Q, hQ, r, _, j, _, t, _, rfl⟩ := ht
  change Q.k + Q.d < _
  rw [hQ.digits_eq, ← hQ.axes_eq]
  exact Nat.add_lt_add_right hQ.dim_lt d

theorem Requested.bits_lower (ht : Requested g h d T) : 9 ≤ Nat.clog 2 p := by
  obtain ⟨Q, hQ, _⟩ := ht
  exact bits_of_branch (hQ.radix_eq ▸ hQ.branch)

theorem Requested.ball_dimension_le
    (ht : Requested g h (BallLimit.digits (Nat.clog 2 p)) T) :
    T.k + T.d < 4 * axes (Nat.clog 2 p) := by
  have he := ball_digits_le_axes (le_trans (by decide : 2 ≤ 9) ht.bits_lower)
  have hd := ht.dimension_le
  omega

theorem Requested.pair_dimension_le
    (ht : Requested g h (PairLimit.digits (Nat.clog 2 p)) T) :
    T.k + T.d < 5 * axes (Nat.clog 2 p) := by
  have he := PairLimit.digits_le_axes (le_trans (by decide : 2 ≤ 9) ht.bits_lower)
  have hd := ht.dimension_le
  omega

end DLog.BallWindow
