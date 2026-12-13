import DLog.LinearShell
import DLog.ShellCount
import DLog.Elementary
import DLog.Box

/-!
# Supplying the linear interpolation bounds from integer shells

The fixed complex weight can incorporate any phase and inner window sum. The
outer sample at a rate is represented as a Gaussian series on the integer
lattice, with absolute convergence proved before grouping by squared norm.
-/

namespace DLog.LinearShell

open Finset BallInterpolation IntegerBall

variable {k N b : ℕ} {W : ℝ}

/-- The elementary radius estimate used to check the size of the node set. -/
theorem radius_bound (a : ℕ) {B : ℕ} (hB : 2 ≤ B) : a * B ^ 2 ≤ B ^ (2 * a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases ha : a = 0
    · subst a
      simp
    have hstep : a + 1 ≤ a * B ^ 2 := by
      have h := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hB 2)
      omega
    rw [Nat.mul_succ 2 a, pow_add]
    exact Nat.mul_le_mul_right _ (hstep.trans ih)

theorem count_of_radius {a B : ℕ} (hB : 2 ≤ B) (hN : N ≤ a * B ^ 2)
    (hp : B ^ a < 2 ^ b) : N + 1 ≤ 2 ^ (2 * b) := by
  have h := Nat.pow_lt_pow_left hp (by decide : (2 : ℕ) ≠ 0)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm a 2, Nat.mul_comm b 2] at h
  exact Nat.succ_le_of_lt ((hN.trans (radius_bound a hB)).trans_lt h)

/-- Integer numerators of dyadic nodes from the rational Gaussian evaluator.
Other node routines may use the same interface by proving `Nodes`. -/
def integerNodes (N b : ℕ) (i : Index N) : ℤ :=
  let t := sampleBits N b
  round (Exponentials.gaussian (rate N b i ^ 2) t * 2 ^ t)

/-- Cache each dyadic node once for use in the common numerator and every
weight denominator. -/
def extract (b : ℕ) (v : Index N → ℤ × ℤ) : ℤ × ℤ :=
  let u := Vector.ofFn (integerNodes N b)
  integerOutput b u.get v

theorem extract_eq (b : ℕ) (v : Index N → ℤ × ℤ) :
    extract b v = integerOutput b (integerNodes N b) v := by
  have hu : (Vector.ofFn (integerNodes N b)).get = integerNodes N b := by
    funext i
    exact Vector.get_ofFn _ _
  simp only [extract, hu]

theorem integerNodes_valid (N b : ℕ) : Nodes b (nodeValues b (integerNodes N b)) := by
  intro i
  let t := sampleBits N b
  let q := Exponentials.gaussian (rate N b i ^ 2) t
  have hq : |(q : ℝ) - exactNode N b i| ≤ eps t := by
    simpa only [q, exactNode, sigma, Rat.cast_pow, eps] using
      Exponentials.gaussian_error (sq_nonneg (rate N b i)) t
  have hr : |nodeValues b (integerNodes N b) i - (q : ℝ)| ≤ eps t := by
    change |decode t (round (q * 2 ^ t)) - (q : ℝ)| ≤ eps t
    rw [← Rat.round_cast (α := ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    exact decode_round _ _
  rw [abs_sub_comm]
  refine (abs_sub_le _ (q : ℝ) _).trans ((add_le_add hr hq).trans ?_)
  rw [← two_mul]
  have ht : 1 + precision N b ≤ t := by unfold t sampleBits; omega
  simpa only [pow_one] using scale_eps ht

noncomputable section

/-- Coefficients of the shell generating function for a fixed window. -/
def shellCoeff (f : (Fin k → ℤ) → ℂ) (s : ℕ) : ℂ :=
  ∑ x ∈ ShellCount.shell k s, f x

theorem shellCoeff_sum (N : ℕ) (f : (Fin k → ℤ) → ℂ) :
    ∑ s ∈ range (N + 1), shellCoeff f s = ∑ x ∈ ball k N, f x :=
  ShellCount.sum_shells N f

theorem shellBound_of_weights (hk : 2 * k + 1 ≤ 2 ^ b) (hW : 0 ≤ W)
    (hvol : ((ball k N).card : ℝ) * W ≤ 2 ^ (2 * b))
    {f : (Fin k → ℤ) → ℂ} (hf : ∀ x, ‖f x‖ ≤ W) :
    ShellBound N b (shellCoeff f) where
  head := (ShellCount.sum_norm_shells_le (le_refl (ball k N).card) f hW (fun x _ => hf x)).trans hvol
  tail r _ := by
    refine (ShellCount.norm_shell_sum_le (le_refl (ball k N).card) r f hW
      (fun x _ => hf x)).trans ?_
    rw [pow_add, pow_mul (2 : ℝ) b]
    exact mul_le_mul hvol (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _)
      (by positivity) (by positivity)

/-- The integer volume test in the linear plan corresponds to the weight
bound twice the volume of the inner box. -/
theorem shellBound_of_volume {V : ℕ} (hk : 2 * k + 1 ≤ 2 ^ b)
    (hvol : 2 * V * (ball k N).card ≤ 2 ^ (2 * b))
    {f : (Fin k → ℤ) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 2 * V) :
    ShellBound N b (shellCoeff f) := by
  refine shellBound_of_weights hk (by positivity) ?_ hf
  rw [mul_comm]
  exact_mod_cast hvol

/-- Gaussian used to sample the outer integer lattice at a prescribed rate. -/
def gaussianAt (N b : ℕ) (i : Index N) (x : Fin k → ℤ) : ℝ :=
  Poisson.sample (fun _ => (sigma N b i)⁻¹) 0 x

theorem gaussianAt_eq (b : ℕ) (i : Index N) (x : Fin k → ℤ) :
    gaussianAt N b i x = exactNode N b i ^ normSq x := by
  rw [gaussianAt, Poisson.sample, Poisson.gauss, exactNode, ← Real.exp_nat_mul]
  simp only [Pi.zero_apply, sub_zero, div_inv_eq_mul, mul_pow, ← sum_mul, ← normSq_cast]
  congr 1
  ring

theorem gaussianAt_summable (b : ℕ) (i : Index N)
    {f : (Fin k → ℤ) → ℂ} (hf : ∀ x, ‖f x‖ ≤ W) :
    Summable (fun x => ‖f x * (gaussianAt N b i x : ℂ)‖) := by
  have hs : 0 < sigma N b i :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (start_one b)) (start_le_sigma b i)
  have hg : Summable (gaussianAt (k := k) N b i) :=
    (Poisson.hasSum_sample (fun _ => inv_pos.mpr hs) _).summable
  refine (hg.mul_left W).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  have hp : 0 < gaussianAt N b i x := Poisson.sample_pos _ _ _
  rw [norm_mul, Complex.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_right (hf x) hp.le

/-- Absolute convergence justifies regrouping the lattice by squared norm. -/
theorem tsum_shells {f : (Fin k → ℤ) → ℂ} (hf : Summable f) :
    (∑' x, f x) = ∑' s, shellCoeff f s := by
  let e := Equiv.sigmaFiberEquiv (normSq (k := k))
  have h : Summable (fun v => f (e v)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, h.tsum_sigma]
  apply tsum_congr
  intro s
  have he : {x : Fin k → ℤ | normSq x = s} = (ShellCount.shell k s : Set (Fin k → ℤ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_coe, ShellCount.mem_shell]
  change (∑' x : {x : Fin k → ℤ | normSq x = s}, f x.val) = _
  rw [he, Finset.tsum_subtype']
  rfl

theorem gaussian_sum_eq_series (b : ℕ) (i : Index N)
    {f : (Fin k → ℤ) → ℂ} (hf : ∀ x, ‖f x‖ ≤ W) :
    (∑' x, f x * (gaussianAt N b i x : ℂ)) = series (shellCoeff f) (exactNode N b i) := by
  rw [tsum_shells (gaussianAt_summable b i hf).of_norm, series]
  apply tsum_congr
  intro s
  unfold shellCoeff
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  dsimp only
  rw [gaussianAt_eq, ShellCount.mem_shell.mp hx, Complex.ofReal_pow]


/-- From samples of an absolutely convergent lattice sum to the desired
finite ball sum, for general fixed complex weights. -/
theorem lattice_output_error_lt {V : ℕ} {u : Index N → ℤ} {v : Index N → ℤ × ℤ}
    {f : (Fin k → ℤ) → ℂ} {target : ℂ}
    (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) (hk : 2 * k + 1 ≤ 2 ^ b)
    (hvol : 2 * V * (ball k N).card ≤ 2 ^ (2 * b))
    (hf : ∀ x, ‖f x‖ ≤ 2 * V) (hx : Nodes b (nodeValues b u))
    (hv : ∀ i, ‖sampleValues b v i - ∑' x, f x * (gaussianAt N b i x : ℂ)‖ ≤
      eps (precision N b))
    (hwindow : ‖(∑ x ∈ ball k N, f x) - target‖ ≤ eps (28 * b)) :
    ‖decodePair (outputBits b) (integerOutput b u v) - target‖ < eps (20 * b) := by
  refine integerOutput_error_lt hb hm (shellBound_of_volume hk hvol hf) hx ?_ ?_
  · intro i
    rw [← gaussian_sum_eq_series b i hf]
    exact hv i
  · rw [shellCoeff_sum]
    exact hwindow

/-! ## The fixed inner box window -/

variable {d : ℕ} {z : Fin d → ℤ} {L : Fin d → ℕ}
    {phase : (Fin k → ℤ) → (Fin d → ℤ) → ℂ}

/-- The finite inner sum for a given outer lattice vector. -/
def boxValue (z : Fin d → ℤ) (L : Fin d → ℕ)
    (phase : (Fin k → ℤ) → (Fin d → ℤ) → ℂ) (x : Fin k → ℤ) : ℂ :=
  ∑ y ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)), phase x y

/-- A single common inner window for every outer sample. -/
def windowValue (b : ℕ) (z : Fin d → ℤ) (L : Fin d → ℕ)
    (phase : (Fin k → ℤ) → (Fin d → ℤ) → ℂ) (x : Fin k → ℤ) : ℂ :=
  ∑' y, phase x y * Box.weight b (Nat.clog 2 (b + 1)) z L y

theorem boxValue_bound (z : Fin d → ℤ) (L : Fin d → ℕ)
    (hp : ∀ x y, ‖phase x y‖ ≤ 1) (x : Fin k → ℤ) :
    ‖boxValue z L phase x‖ ≤ ((∏ i, L i : ℕ) : ℝ) := by
  unfold boxValue
  refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ 1 (fun y _ => hp x y))).trans_eq ?_
  simp only [Fintype.card_piFinset, Boundary.card_interval, nsmul_eq_mul, mul_one]

/-- Keep the volume in the one-vector estimate until the outer ball has
also been counted. -/
theorem windowValue_error (hb : 4 ≤ b) (z : Fin d → ℤ) (hL : ∀ i, 0 < L i)
    (hmax : ∀ i, L i ≤ 2 ^ b) (hp : ∀ x y, ‖phase x y‖ ≤ 1) (x : Fin k → ℤ) :
    ‖windowValue b z L phase x - boxValue z L phase x‖ ≤
      (4 : ℝ) ^ d * ((∏ i, L i : ℕ) : ℝ) * eps (32 * b) := by
  have hJ := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < b + 1)
  have hcut : 64 * b < 2 ^ Nat.clog 2 (b + 1) * Box.basePrecision b := by
    have h := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (b + 1))
      (Box.precision_pos hb)
    omega
  have h := Sparse.integer_box_bound (le_trans (by decide) (Box.precision_pos hb))
    hJ hcut (fun i => Boundary.interval (z i) (L i)) (Box.approx b z L)
    (fun i j _ => Box.coordinate hb z L hL hmax i j) (phase x) (hp x)
  rw [norm_sub_rev, Nat.cast_prod]
  simpa only [Boundary.card_interval, boxValue, windowValue, Box.weight, eps] using h.2.2.2

theorem windowValue_bound (hb : 4 ≤ b) (hd : d ≤ b) (z : Fin d → ℤ)
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b)
    (hp : ∀ x y, ‖phase x y‖ ≤ 1) (x : Fin k → ℤ) :
    ‖windowValue b z L phase x‖ ≤ 2 * ((∏ i, L i : ℕ) : ℝ) := by
  have he : (4 : ℝ) ^ d * eps (32 * b) ≤ 1 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact (scale_eps (by omega : 2 * d + 0 ≤ 32 * b)).trans (eps_le_one 0)
  have h := norm_sub_le_norm_sub_add_norm_sub (windowValue b z L phase x)
    (boxValue z L phase x) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans ((add_le_add (windowValue_error hb z hL hmax hp x)
    (boxValue_bound z L hp x)).trans ?_)
  rw [mul_right_comm, two_mul]
  exact add_le_add (mul_le_of_le_one_left (by positivity) he) le_rfl

theorem window_error (hb : 4 ≤ b) (hd : d ≤ b) (z : Fin d → ℤ)
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b)
    (hvol : 2 * (∏ i, L i) * (ball k N).card ≤ 2 ^ (2 * b))
    (hp : ∀ x y, ‖phase x y‖ ≤ 1) :
    ‖(∑ x ∈ ball k N, windowValue b z L phase x) -
      ∑ x ∈ ball k N, boxValue z L phase x‖ ≤ eps (28 * b) := by
  rw [← sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
    (fun x _ => windowValue_error hb z hL hmax hp x))).trans ?_
  rw [nsmul_eq_mul]
  have hsize : ((∏ i, L i : ℕ) : ℝ) * (ball k N).card ≤ 2 ^ (2 * b) := by
    have h : (∏ i, L i) * (ball k N).card ≤ 2 ^ (2 * b) := by
      rw [mul_assoc] at hvol
      omega
    exact_mod_cast h
  calc
    _ = (4 : ℝ) ^ d * (((∏ i, L i : ℕ) : ℝ) * (ball k N).card) * eps (32 * b) := by ring
    _ ≤ 4 ^ d * (2 : ℝ) ^ (2 * b) * eps (32 * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity)) (eps_pos _).le
    _ ≤ _ := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      exact scale_eps (by omega)

/-- Concrete box and ball bounds discharge the shell and window hypotheses.
The remaining numerical input is an absolute error bound for each sample. -/
theorem extract_error_lt {v : Index N → ℤ × ℤ}
    (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) (hk : 2 * k + 1 ≤ 2 ^ b)
    (hd : d ≤ b) (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b)
    (hvol : 2 * (∏ i, L i) * (ball k N).card ≤ 2 ^ (2 * b))
    (hp : ∀ x y, ‖phase x y‖ ≤ 1)
    (hv : ∀ i, ‖sampleValues b v i -
      ∑' x, windowValue b z L phase x * (gaussianAt N b i x : ℂ)‖ ≤ eps (precision N b)) :
    ‖decodePair (outputBits b) (extract b v) -
      ∑ x ∈ ball k N, boxValue z L phase x‖ < eps (20 * b) := by
  rw [extract_eq]
  exact lattice_output_error_lt hb hm hk hvol (windowValue_bound hb hd z hL hmax hp)
    (integerNodes_valid N b) hv (window_error hb hd z hL hmax hvol hp)

end
end DLog.LinearShell
