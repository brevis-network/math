import DLog.PairCombine
import DLog.BallWindowBounds

/-!
# Shell interpolation for a real paired-quadrature sample

At each fixed damping and phase node the weight in the filter coordinates
is an absolutely summable real Gaussian. The same weight is used on every
outer shell. The low shells therefore add to the real sample exactly.
-/

namespace DLog.PairShell

open Finset Matrix Real
open DLog.BallPhase (Task)
open DLog.AnalyticSums (Pairs Lattice Sizes side energy)
open DLog.PairCombine (Window DampingIndex PhaseIndex dampingPoint phasePoint character)
open DLog.BallInterpolation (Index node series value)
open DLog.IntegerBall (ball normSq)
open DLog.Precision (eps)

variable {m L C : ℕ} {T : Task} {W : Window T.d} {P : Pairs T.d m} {ε τ σ : ℝ}

/-- Only the bit parameter changes. The lattice and node indices are unchanged. -/
def raised (T : Task) (C : ℕ) : Task := { T with b := 512 * C }

def shift (T : Task) (C : ℕ) := BallWindow.shift (raised T C)
def work (T : Task) (C : ℕ) := BallWindow.work (raised T C)
def nodeApprox (T : Task) (C : ℕ) (j : Index T.N) := BallTheta.nodeApprox (raised T C) j

/-- Concrete rational shell extraction, with both output components rounded. -/
def output (T : Task) (C : ℕ) (v : Index T.N → ℚ × ℚ) : ℚ × ℚ :=
  BallInterpolation.output (512 * C) (nodeApprox T C) v

theorem shift_pos (T : Task) (C : ℕ) : 0 < shift T C := BallWindow.shift_pos _

theorem shift_sufficient (T : Task) (C : ℕ) :
    BallInterpolation.tailBits T.N (512 * C) ≤ 3 * shift T C ^ 2 :=
  BallWindow.shift_sufficient (raised T C)

theorem work_poly (T : Task) (C : ℕ) :
    work T C ≤ 1024 * (T.N + 512 * C + 1) ^ 3 := BallWindow.work_poly (raised T C)

theorem node_error (T : Task) (C : ℕ) (j : Index T.N) :
    |node T.N (shift T C) j - (nodeApprox T C j : ℝ)| ≤ eps (work T C) :=
  BallTheta.node_error (raised T C) j

theorem separated (T : Task) (C : ℕ) {i j : Index T.N} (hij : i ≠ j) :
    nodeApprox T C i - nodeApprox T C j ≠ 0 :=
  BallWindowSolve.separated (raised T C) hij

noncomputable section

/-- The outer Gaussian has reciprocal width equal to the shifted shell index. -/
def argument (T : Task) (C : ℕ) (j : Index T.N) : ℝ := (shift T C : ℝ) + j.val

theorem argument_pos (T : Task) (C : ℕ) (j : Index T.N) : 0 < argument T C j := by
  have := shift_pos T C
  unfold argument
  positivity

theorem phasePoint_mem (k : PhaseIndex C) : phasePoint k ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  unfold phasePoint AnalyticSums.realGrid
  rw [zero_add]
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · norm_num
  have hk : (k.val : ℝ) ≤ ((64 * C : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  refine (mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 1 / 4 / ((64 * C : ℕ) : ℝ))).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

theorem phasePoint_bound (k : PhaseIndex C) : |phasePoint k| ≤ 2 := by
  have hh := phasePoint_mem k
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans (by norm_num)

/-- The damped real weight is independent of the outer vector and shell node. -/
def weight {d : ℕ} (W : Window d) (P : Pairs d m) (ε τ : ℝ) (y : Lattice d) : ℝ :=
  exp (-π * (P.diagonal W.width W.center ε y - τ * P.cross W.width W.center y))

theorem weight_pos {d : ℕ} (W : Window d) (P : Pairs d m) (ε τ : ℝ) (y : Lattice d) :
    0 < weight W P ε τ y := exp_pos _

theorem weight_le {d : ℕ} (W : Window d) (P : Pairs d m) (he : 2 ≤ ε) (ht : |τ| ≤ 2)
    (y : Lattice d) :
    weight W P ε τ y ≤ exp ((d : ℝ) * (3 * π)) * exp (-π * energy W.width W.center y / 2) := by
  have h := AnalyticSums.coupled_lower (P.diagonal_lower W.width W.center he y)
    (P.cross_bound W.width W.center y) ht
  unfold weight
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]

theorem weight_summable {d : ℕ} {W : Window d} (hw : ∀ i, 0 < W.width i) (P : Pairs d m)
    (he : 2 ≤ ε) (ht : |τ| ≤ 2) : Summable (weight W P ε τ) :=
  ((AnalyticSums.gaussian_summable hw W.center (by norm_num : (0 : ℝ) < 2)).mul_left
    (exp ((d : ℝ) * (3 * π)))).of_nonneg_of_le (fun y => (weight_pos _ _ _ _ y).le)
      (weight_le W P he ht)

/-- An unconditional mass estimate under the width and dimension hypotheses
of the real quadrature rule. -/
theorem weight_mass {d b : ℕ} {W : Window d} (hd : d ≤ b)
    (hw : ∀ i, 0 < W.width i) (hmax : ∀ i, W.width i ≤ side b d)
    (P : Pairs d m) (he : 2 ≤ ε) (ht : |τ| ≤ 2) :
    ∑' y, weight W P ε τ y ≤ (2 : ℝ) ^ (20 * b) := by
  have h := AnalyticSums.phase_mass_binary
    (show 1 ≤ 2 ^ b from Nat.one_le_pow _ _ (by decide)) hd (le_refl b)
  rw [Nat.cast_one, one_mul, mul_pow, ← exp_nat_mul] at h
  have hs := (AnalyticSums.gaussian_summable hw W.center (by norm_num : (0 : ℝ) < 2)).mul_left
    (exp ((d : ℝ) * (3 * π)))
  refine ((weight_summable hw P he ht).tsum_le_tsum (weight_le W P he ht) hs).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (AnalyticSums.gaussian_mass hw hmax W.center
    (by norm_num : (0 : ℝ) < 2)) (exp_pos _).le).trans h

/-- One filter sum and its shell coefficients. The window, damping and
quadrature data are fixed before choosing a shell sample. -/
def slice (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ : ℝ) (x : Lattice T.k) : ℂ :=
  ∑' y, character T x y * (weight W P ε τ y : ℂ)

def coeff (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ : ℝ) (s : ℕ) : ℂ :=
  ∑ x ∈ ShellCount.shell T.k s, slice T W P ε τ x

theorem slice_norm (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ : ℝ)
    (x : Lattice T.k) (y : Lattice T.d) :
    ‖character T x y * (weight W P ε τ y : ℂ)‖ = weight W P ε τ y := by
  rw [norm_mul, PairCombine.character_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _ _ _ _ _).le]

theorem slice_le (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hs : Summable (weight W P ε τ)) (x : Lattice T.k) :
    ‖slice T W P ε τ x‖ ≤ ∑' y, weight W P ε τ y := by
  have he := funext (slice_norm T W P ε τ x)
  unfold slice
  exact (norm_tsum_le_tsum_norm (he.symm ▸ hs)).trans_eq (congrArg tsum he)

theorem low_shells (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (j : DampingIndex L) (k : PhaseIndex C) :
    ∑ s ∈ range (T.N + 1), coeff T W P (dampingPoint j) (phasePoint k) s =
      PairCombine.atReal (ball T.k T.N) (character T) W P j k :=
  ShellCount.sum_shells _ _

/-- Even the weak task specification bounds the dimension by the number
of points of the ball. The positive coordinate vectors give an injection. -/
theorem rank_le (hv : T.Valid) : T.k ≤ 2 ^ T.b := by
  let f : Fin T.k → Lattice T.k := fun i => Pi.single i 1
  have hf (i : Fin T.k) : normSq (f i) = 1 := by
    rw [normSq, sum_eq_single i]
    · simp [f]
    · intro k _ hk
      simp [f, hk]
    · simp
  have hc : (univ : Finset (Fin T.k)).card ≤ (ball T.k T.N).card := by
    apply card_le_card_of_injOn f
    · intro i _
      exact IntegerBall.mem_ball.mpr ((hf i).trans_le hv.radius)
    · intro i _ j _ h
      by_contra hij
      have h' := congrFun h i
      simp [f, hij] at h'
  rw [card_univ, Fintype.card_fin] at hc
  exact hc.trans hv.lattice

theorem shell_factor (hv : T.Valid) : 2 * (T.k : ℝ) + 1 ≤ 2 ^ (T.b + 2) := by
  have hk := rank_le hv
  have hp : 0 < 2 ^ T.b := by positivity
  exact_mod_cast (show 2 * T.k + 1 ≤ 2 ^ (T.b + 2) by rw [pow_add]; omega)

/-- Starting at the zero shell gives a bound for every coefficient. -/
theorem coeff_le (hv : T.Valid) (hC : T.b ≤ C) (hs : Summable (weight W P ε τ))
    (hm : ∑' y, weight W P ε τ y ≤ (2 : ℝ) ^ (20 * T.b)) (s : ℕ) :
    ‖coeff T W P ε τ s‖ ≤ (2 : ℝ) ^ (512 * C + 1 + 2 * (512 * C) * (s + 1)) := by
  have hsub : ball T.k 0 ⊆ ball T.k T.N :=
    fun _ hx => IntegerBall.mem_ball.mpr ((IntegerBall.mem_ball.mp hx).trans (Nat.zero_le _))
  have h := ShellCount.norm_shell_sum_le ((card_le_card hsub).trans hv.lattice) s
    (slice T W P ε τ) (by positivity : 0 ≤ (2 : ℝ) ^ (20 * T.b))
    (fun x _ => (slice_le T W P hs x).trans hm)
  rw [zero_add] at h
  push_cast at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (shell_factor hv) s) (by positivity)).trans ?_)
  rw [← pow_mul, ← pow_add, ← pow_add]
  have hb := hv.bits
  exact pow_le_pow_right₀ (by norm_num) (by
    nlinarith [Nat.mul_le_mul_right s hC, Nat.mul_le_mul_right s hb])

/-- The total of the low shells costs at most one factor for the ball. -/
theorem coeff_mass (hv : T.Valid) (hC : T.b ≤ C) (hs : Summable (weight W P ε τ))
    (hm : ∑' y, weight W P ε τ y ≤ (2 : ℝ) ^ (20 * T.b)) :
    ∑ s ∈ range (T.N + 1), ‖coeff T W P ε τ s‖ ≤ (2 : ℝ) ^ (2 * (512 * C) + 1) := by
  have h := ShellCount.sum_norm_shells_le hv.lattice (slice T W P ε τ)
    (by positivity : 0 ≤ (2 : ℝ) ^ (20 * T.b)) (fun x _ => (slice_le T W P hs x).trans hm)
  push_cast at h
  refine h.trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def matrix (T : Task) := T.A.map (Rat.cast : ℚ → ℝ)
def linear (T : Task) (i : Fin T.d) : ℝ := T.c i
def realVec {d : ℕ} (x : Lattice d) : Fin d → ℝ := fun i => (x i : ℝ)

theorem character_eq (T : Task) (x : Lattice T.k) (y : Lattice T.d) :
    character T x y = Poisson.e (Poisson.frequency (matrix T) (linear T) x ⬝ᵥ realVec y) := by
  rw [Poisson.frequency, add_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
  simp [character, Poisson.e, BallPhase.turn, matrix, linear, realVec, dotProduct, mulVec]

/-- Both quadratic terms use real coefficients before Poisson transformation. -/
def initial (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ σ : ℝ)
    (p : Lattice T.k × Lattice T.d) : ℂ :=
  (exp (-π * (σ ^ 2 * (realVec p.1 ⬝ᵥ realVec p.1) +
    (P.diagonal W.width W.center ε p.2 - τ * P.cross W.width W.center p.2))) : ℂ) *
      Poisson.e (Poisson.frequency (matrix T) (linear T) p.1 ⬝ᵥ realVec p.2)

def outer {d : ℕ} (σ : ℝ) (x : Lattice d) : ℝ :=
  exp (-π * (σ ^ 2 * (realVec x ⬝ᵥ realVec x)))

theorem outer_eq {d : ℕ} (σ : ℝ) (x : Lattice d) :
    outer σ x = Poisson.sample (fun _ => σ⁻¹) 0 x := by
  simp only [outer, Poisson.sample, Poisson.gauss, Pi.zero_apply, sub_zero, div_inv_eq_mul,
    realVec, dotProduct, mul_pow, mul_sum]
  congr 2
  funext i
  ring

theorem initial_eq (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ σ : ℝ)
    (x : Lattice T.k) (y : Lattice T.d) :
    initial T W P ε τ σ (x, y) =
      (character T x y * (weight W P ε τ y : ℂ)) * (outer σ x : ℂ) := by
  rw [character_eq]
  simp only [initial, weight, outer, mul_add, exp_add, Complex.ofReal_mul]
  ring

theorem initial_norm (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ σ : ℝ)
    (p : Lattice T.k × Lattice T.d) :
    ‖initial T W P ε τ σ p‖ =
      Poisson.sample (fun _ => σ⁻¹) 0 p.1 * weight W P ε τ p.2 := by
  rw [← outer_eq, ← Prod.eta p, initial_eq, norm_mul, slice_norm, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ outer σ p.1 from (exp_pos _).le), mul_comm]

theorem initial_summable (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hs : Summable (weight W P ε τ)) (hσ : 0 < σ) :
    Summable (fun p => ‖initial T W P ε τ σ p‖) := by
  have hx := (Poisson.hasSum_sample (fun _ : Fin T.k => inv_pos.mpr hσ) 0).summable
  simp only [initial_norm]
  exact hx.mul_of_nonneg hs (fun x => (Poisson.sample_pos _ _ x).le)
    (fun y => (weight_pos _ _ _ _ y).le)

theorem outer_node (T : Task) (C : ℕ) (j : Index T.N) (x : Lattice T.k) :
    outer (argument T C j) x = node T.N (shift T C) j ^ normSq x := by
  rw [outer, argument, node, ← exp_nat_mul, IntegerBall.normSq_cast]
  simp only [realVec, dotProduct, sq]
  congr 1
  ring

def sample (T : Task) (W : Window T.d) (P : Pairs T.d m) (ε τ : ℝ) (C : ℕ)
    (j : Index T.N) : ℂ :=
  ∑' p, initial T W P ε τ (argument T C j) p

theorem sample_hasSum (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hs : Summable (weight W P ε τ)) (C : ℕ) (j : Index T.N) :
    HasSum (fun s => coeff T W P ε τ s * (node T.N (shift T C) j : ℂ) ^ s)
      (sample T W P ε τ C j) := by
  have h := (initial_summable T W P hs (argument_pos T C j)).of_norm
  have hg := h.prod.hasSum.tsum_fiberwise normSq
  rw [sample, h.tsum_prod]
  convert! hg using 1
  funext s
  rw [_root_.tsum_subtype _ (fun x => ∑' y, initial T W P ε τ (argument T C j) (x, y)),
    tsum_eq_sum (s := ShellCount.shell T.k s), coeff, sum_mul]
  · refine sum_congr rfl fun x hx => ?_
    have he := ShellCount.mem_shell.mp hx
    rw [Set.indicator_of_mem (show x ∈ normSq ⁻¹' {s} from he)]
    simp only [slice, initial_eq, outer_node, he, Complex.ofReal_pow, tsum_mul_right]
  · intro x hx
    exact Set.indicator_of_notMem (show x ∉ normSq ⁻¹' {s} from
      fun he => hx (ShellCount.mem_shell.mpr he)) _

theorem series_eq (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hs : Summable (weight W P ε τ)) (C : ℕ) (j : Index T.N) :
    series (coeff T W P ε τ) (node T.N (shift T C) j) = sample T W P ε τ C j :=
  (sample_hasSum T W P hs C j).tsum_eq

/-- Rational data at the true shell nodes suffice. There is no window
replacement error for the damped real Gaussian. -/
theorem output_error (hv : T.Valid) (hC : T.b ≤ C)
    (hs : Summable (weight W P ε τ))
    (hm : ∑' y, weight W P ε τ y ≤ (2 : ℝ) ^ (20 * T.b))
    {v : Index T.N → ℚ × ℚ}
    (hq : ∀ j, ‖value (v j) - sample T W P ε τ C j‖ ≤ eps (work T C)) :
    ‖value (output T C v) - ∑ x ∈ ball T.k T.N, slice T W P ε τ x‖ <
      eps (20 * (512 * C)) := by
  have hb := hv.bits
  refine BallInterpolation.output_error_lt
    (b := 512 * C) (T := work T C) (L := shift T C)
    (a := coeff T W P ε τ) (x := nodeApprox T C) (v := v)
    (by omega) (shift_pos _ _) (shift_sufficient _ _) le_rfl
    (coeff_le hv hC hs hm) (coeff_mass hv hC hs hm) (node_error T C) ?_ ?_
  · intro j
    rw [series_eq T W P hs]
    exact hq j
  · rw [show (∑ s ∈ range (T.N + 1), coeff T W P ε τ s) =
      ∑ x ∈ ball T.k T.N, slice T W P ε τ x from ShellCount.sum_shells _ _, sub_self,
      norm_zero]
    positivity

/-- Specialization to both real grids, with no mass assumption. -/
theorem real_error (hv : T.Valid) (hC : T.b ≤ C) (hd : T.d ≤ T.b)
    (hw : ∀ i, 0 < W.width i) (hmax : ∀ i, W.width i ≤ side T.b T.d)
    (P : Pairs T.d m) (j : DampingIndex L) (k : PhaseIndex C) {v : Index T.N → ℚ × ℚ}
    (hq : ∀ l, ‖value (v l) - sample T W P (dampingPoint j) (phasePoint k) C l‖ ≤
      eps (work T C)) :
    ‖PairCombine.atReal (ball T.k T.N) (character T) W P j k - value (output T C v)‖ ≤
      eps (384 * C) := by
  have he : 2 ≤ dampingPoint j := AnalyticSums.damping_node_ge _ j
  have ht := phasePoint_bound k
  rw [norm_sub_rev]
  exact (output_error hv hC (weight_summable hw P he ht)
    (weight_mass hd hw hmax P he ht) hq).le.trans (Precision.eps_anti (by omega))

/-- The entries before performing the shell interpolation. -/
abbrev Inputs (T : Task) (ι : Type*) (L C : ℕ) :=
  DampingIndex L → ι → PhaseIndex C → Index T.N → ℚ × ℚ

variable {ι : Type*}

def estimates (T : Task) (v : Inputs T ι L C) : PairCombine.Samples ι L C :=
  fun j i k => value (output T C (v j i k))

def Accurate (T : Task) (W : Window T.d)
    (Q : DampingIndex L → PairCombine.Rule ι T.d m) (v : Inputs T ι L C) : Prop :=
  ∀ j, ∀ i ∈ (Q j).terms, ∀ k l, ‖value (v j i k l) -
    sample T W ((Q j).pair i) (dampingPoint j) (phasePoint k) C l‖ ≤ eps (work T C)

/-- The sample premise of the two extrapolations is reduced to true
integer-lattice sums at positive real shell nodes. -/
theorem accurate (hv : T.Valid) (hC : T.b ≤ C) (hd : T.d ≤ T.b)
    (hw : ∀ i, 0 < W.width i) (hmax : ∀ i, W.width i ≤ side T.b T.d)
    {Q : DampingIndex L → PairCombine.Rule ι T.d m} {v : Inputs T ι L C}
    (hq : Accurate T W Q v) :
    PairCombine.Accurate (ball T.k T.N) (character T) W Q (estimates T v) :=
  fun j i hi k => real_error hv hC hd hw hmax _ j k (hq j i hi k)

theorem cutoff_ge (T : Task) : T.b ≤ PairProducts.cutoff T.b T.d := by
  unfold PairProducts.cutoff PairProducts.lam
  omega

end
end DLog.PairShell
