import DLog.BallWindowSolve
import DLog.RationalCoordinates
import DLog.RationalCenters
import DLog.Exponentials

/-!
# A direct, certified evaluator for the lattice calls of ball interpolation

This is a mathematical reference implementation. It uses a complete
closed ball in the original lattice. The radius accounts for the given
basis and precision, with no assumption of a reduced basis. The proof
provides an unconditional correctness test for the oracle interface.
It makes no single-exponential complexity claim for this implementation.
-/

namespace DLog.BallThetaReference

open Matrix Finset Real
open Precision (eps)
open BallInterpolation (value)
open RationalGeometry (QMat QV castMatrix castVec)
open Triangular (Mat V Positive)
open SplitGeometry (order thetaCenter thetaPhase)
open Enumeration (Coeff energy outside factors)

variable {d : ℕ}

/-- An upper bound on the one-axis mass factor at width two in terms
of the rational squared length. -/
def factor (q : ℚ) : ℕ := 3 + 2 * ⌈q⁻¹⌉₊

private theorem factor_le {q : ℚ} (hq : 0 < q) :
    1 + 2 / √(q : ℝ) ≤ (factor q : ℝ) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs := Real.sqrt_pos_of_pos hp
  have he : (q : ℝ)⁻¹ ≤ (⌈q⁻¹⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil q⁻¹
  have hb : 1 / √(q : ℝ) ≤ 1 + (q : ℝ)⁻¹ := by
    rcases le_total 1 (q : ℝ) with h | h
    · exact (one_div_le_one_div_of_le zero_lt_one (Real.one_le_sqrt.mpr h)).trans
        (by rw [div_one]; exact le_add_of_nonneg_right (by positivity))
    · have hu : (q : ℝ) ≤ √(q : ℝ) := by
        have hh := Real.sqrt_le_one.mpr h
        exact (Real.sq_sqrt hp.le).symm.trans_le (by rw [sq]; exact mul_le_of_le_one_right hs.le hh)
      exact (one_div_le_one_div_of_le hp hu).trans (by
        rw [one_div]; exact le_add_of_nonneg_left zero_le_one)
  unfold factor
  push_cast
  rw [show 2 / √(q : ℝ) = 2 * (1 / √(q : ℝ)) by ring]
  linarith

def massBound (sq : List ℚ) : ℕ := (sq.map factor).prod

private theorem factors_le {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q) :
    factors 2 (ExactBall.lengths sq) ≤ (massBound sq : ℝ) := by
  induction sq with
  | nil => simp [factors, ExactBall.lengths, massBound]
  | cons q sq ih =>
    have hq := hs q (by simp)
    have hp := ih fun a ha => hs a (by simp [ha])
    have hn : 0 ≤ factors 2 (ExactBall.lengths sq) :=
      zero_le_one.trans (Enumeration.factors_ge_one (by norm_num)
        (ExactBall.lengths_pos fun a ha => hs a (by simp [ha])))
    change (1 + 2 / √(q : ℝ)) * factors 2 (ExactBall.lengths sq) ≤ _
    simp only [massBound, List.map_cons, List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (factor_le hq) hp hn (by positivity)

/-- Squared radius. Rounded logarithms suffice because the tail has
the factor `exp (-π R² / 2)`. -/
def budget (sq : List ℚ) (t : ℕ) : ℕ := Nat.clog 2 (massBound sq) + (t + 1)

private theorem tail_bound {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q) (t : ℕ) :
    exp (-π * (√(budget sq t : ℝ)) ^ 2 / 2) * factors 2 (ExactBall.lengths sq) ≤
      eps (t + 1) := by
  let B := budget sq t
  have hB : 0 ≤ (B : ℝ) := by positivity
  have hexp : exp (-π * (√(B : ℝ)) ^ 2 / 2) ≤ eps B := by
    rw [Real.sq_sqrt hB]
    calc
      _ ≤ exp (-(B : ℝ)) := exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
      _ ≤ _ := by
        rw [Real.exp_neg, eps, one_div, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity)]
        have h := Real.exp_nat_mul 1 B
        rw [mul_one] at h
        rw [h]
        exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le B
  have hm : factors 2 (ExactBall.lengths sq) ≤ (2 : ℝ) ^ Nat.clog 2 (massBound sq) :=
    (factors_le hs).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (massBound sq))
  rw [mul_comm]
  exact (mul_le_mul hm hexp (exp_pos _).le (by positivity)).trans_eq (Precision.scale_eps rfl)

private theorem closed_ball_error {s : List ℝ} (hs : ∀ h ∈ s, 0 < h)
    (C : List ℤ → ℝ) (R : ℝ) (f : Coeff s → ℂ)
    (hf : ∀ p, ‖f p‖ = exp (-π * energy C s [] p)) :
    ‖(∑' p, f p) - ∑ p ∈ Precision.ball C hs R, f p‖ ≤
      exp (-π * R ^ 2 / 2) * factors 2 s := by
  classical
  obtain ⟨ho, hb⟩ := Enumeration.gaussian_tail_le Box.gaussianMass
    (by norm_num : (0 : ℝ) < 2) (by norm_num) C hs R
  let S := Precision.ball C hs R
  let g := fun p => if p ∈ S then f p else 0
  have hk : Summable g := by
    apply summable_of_hasFiniteSupport
    exact S.finite_toSet.subset fun p hp => by
      by_contra h
      exact hp (if_neg h)
  have hsum : (∑' p, g p) = ∑ p ∈ S, f p := by
    rw [tsum_eq_sum (s := S) (fun p hp => if_neg hp)]
    exact sum_congr rfl fun p hp => if_pos hp
  have hdiff (p : Coeff s) : ‖f p - g p‖ = outside R (energy C s [] p) := by
    dsimp only [g, S]
    simp only [Precision.mem_ball]
    by_cases he : energy C s [] p ≤ R ^ 2
    · simp only [if_pos he, outside, if_neg he.not_gt, sub_self, norm_zero]
    · simp only [if_neg he, outside, if_pos (lt_of_not_ge he), sub_zero, hf]
  have hd : Summable (fun p => ‖f p - g p‖) := ho.congr fun p => (hdiff p).symm
  have hfull : Summable f :=
    (hd.of_norm.add hk).congr (fun p => sub_add_cancel (f p) (g p))
  rw [← hsum, ← hfull.tsum_sub hk]
  exact (norm_tsum_le_tsum_norm hd).trans ((tsum_congr hdiff).trans_le hb)

/-- Read a coefficient list in the reverse triangular traversal order. -/
def decode (d : ℕ) (xs : List ℤ) : Triangular.Z d :=
  (RationalSum.unpack 0 d xs).1

/-- The target lattice uses the primal coordinates only. -/
def scalar (F : QMat d) (c ξ : QV d) (xs : List ℤ) : Exponentials.Scalar :=
  let w := F *ᵥ (fun i => (decode d xs i : ℚ)) + c
  ⟨(1, 0), 1, w ⬝ᵥ w, ξ ⬝ᵥ w⟩

theorem scalar_valid (F : QMat d) (c ξ : QV d) (xs : List ℤ) (ℓ : ℕ) :
    (scalar F c ξ xs).Valid ℓ := by
  refine ⟨by norm_num [scalar], ?_, ?_, ?_⟩
  · dsimp only [scalar]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · have h : RationalInput.value (1, 0) = 1 := by
      apply Complex.ext <;> simp [RationalInput.value]
    simpa only [scalar, h, norm_one] using
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 5 * ℓ))
  · simp [scalar, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]

theorem scalar_eq (F : QMat d) (c ξ : QV d) (xs : List ℤ) :
    (scalar F c ξ xs).exactValue =
      Triangular.primalTerm (castMatrix F) (castVec c) (castVec ξ) (decode d xs) := by
  have h : RationalInput.value (1, 0) = 1 := by
    apply Complex.ext <;> simp [RationalInput.value]
  have hx : castVec (F *ᵥ (fun i => (decode d xs i : ℚ)) + c) =
      Triangular.point (castMatrix F) (decode d xs) + castVec c := by
    rw [RationalGeometry.cast_add, RationalGeometry.cast_mulVec, RationalGeometry.cast_int]
    rfl
  simp only [scalar, Exponentials.Scalar.exactValue, h, Rat.cast_one, sqrt_one, inv_one,
    Complex.ofReal_one, one_mul, RationalGeometry.cast_dot, hx,
    Triangular.primalTerm, Triangular.wave, Triangular.weight, Poisson.e]
  rw [← Complex.ofReal_ratCast, RationalGeometry.cast_dot, hx]


section Coordinates

open SplitGeometry (lengths blockEquiv triangularCenter blockEnergy_eq squared)
open Triangular (point primalTerm)
open RationalCenters (blockCenter blockSq)

private theorem decode_coordinates (R : Mat d) (p : Coeff (lengths R).reverse) :
    decode d (ExactBall.coordinates (lengths R).reverse p) = blockEquiv R p := by
  rw [decode, RationalSum.block_coordinates]
  have h := RationalSum.unpack_append (0 : Triangular.Z 0) (blockEquiv R p)
  rw [List.ofFn_zero, List.reverse_nil, List.nil_append] at h
  rw [h]

private theorem norm_at {F U : Mat d} (hu : Uᵀ * U = 1) (hr : Positive (U * F))
    (c ξ : V d) (p : Coeff (lengths (U * F)).reverse) :
    ‖primalTerm F c ξ (blockEquiv (U * F) p)‖ =
      exp (-π * energy (triangularCenter (U * F) (U *ᵥ c) (fun _ => 0))
        (lengths (U * F)).reverse [] p) := by
  have he (z : Triangular.Z d) : point (U * F) z + U *ᵥ c = U *ᵥ (point F z + c) := by
    rw [mulVec_add, point, point, mulVec_mulVec]
  have hq (x : V d) : squared (U *ᵥ x) = x ⬝ᵥ x := by
    rw [squared, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]
  rw [blockEnergy_eq hr, primalTerm, Triangular.norm_wave, he, hq]
  rfl

/-- Rational Gram data for direct enumeration. -/
@[macro_inline] def gram (F : QMat d) : QMat d := FastMatrix.tabulate (Fᵀ * F)

def shifts (F : QMat d) (c : QV d) : List ℤ → ℚ :=
  blockCenter (gram F) (Fᵀ *ᵥ c) (fun _ => 0)

def axes (F : QMat d) : List ℚ := blockSq (gram F)

private theorem gram_eq (F : QMat d) {U : Mat d} (hu : Uᵀ * U = 1) :
    castMatrix (gram F) = (U * castMatrix F)ᵀ * (U * castMatrix F) := by
  rw [gram, FastMatrix.tabulate_eq, RationalGeometry.cast_mul, RationalGeometry.cast_transpose,
    transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul]

private theorem shifts_eq {F : QMat d} {U : Mat d} (hu : Uᵀ * U = 1)
    (hr : Positive (U * castMatrix F)) (c : QV d) :
    (fun z => (shifts F c z : ℝ)) =
      triangularCenter (U * castMatrix F) (U *ᵥ castVec c) (fun _ => 0) := by
  have hv : castVec (Fᵀ *ᵥ c) = (U * castMatrix F)ᵀ *ᵥ (U *ᵥ castVec c) := by
    rw [RationalGeometry.cast_mulVec, RationalGeometry.cast_transpose, transpose_mul,
      mulVec_mulVec, Matrix.mul_assoc, hu, Matrix.mul_one]
  simpa only [shifts, Rat.cast_zero] using
    RationalCenters.blockCenter_eq hr (gram_eq F hu) hv (fun _ => 0)

private theorem axes_eq {F : QMat d} {U : Mat d} (hu : Uᵀ * U = 1)
    (hr : Positive (U * castMatrix F)) :
    (∀ q ∈ axes F, 0 < q) ∧ ExactBall.lengths (axes F) = (lengths (U * castMatrix F)).reverse :=
  RationalCenters.blockSq_spec hr (gram_eq F hu)

private theorem ball_transfer {s t : List ℝ} (he : s = t) (C : List ℤ → ℝ)
    (hs : ∀ h ∈ s, 0 < h) (ht : ∀ h ∈ t, 0 < h) (R : ℝ) :
    (Precision.ball C hs R).map (ExactBall.encode s) =
      (Precision.ball C ht R).map (ExactBall.encode t) := by
  subst t
  rfl

def points (F : QMat d) (c : QV d) (t : ℕ) : Finset (List ℤ) :=
  let sq := axes F
  ExactBall.rationalBall (shifts F c) sq (budget sq t)

private theorem points_eq {F : QMat d} {U : Mat d} (hu : Uᵀ * U = 1)
    (hr : Positive (U * castMatrix F)) (c : QV d) (t : ℕ)
    (hs : ∀ h ∈ (lengths (U * castMatrix F)).reverse, 0 < h) :
    points F c t =
      (Precision.ball (triangularCenter (U * castMatrix F) (U *ᵥ castVec c) (fun _ => 0))
        hs (√(budget (axes F) t : ℝ))).map (ExactBall.encode _) := by
  obtain ⟨hp, he⟩ := axes_eq hu hr
  dsimp only [points]
  rw [ExactBall.rationalBall_eq _ hp (by positivity), shifts_eq hu hr, Rat.cast_natCast]
  exact ball_transfer he _ _ _ _

/-- The rational ball contains exactly the summands required by the tail
estimate. The orthogonal frame is used only to prove this fact. -/
theorem truncation_error {F : QMat d} (hf : F.det ≠ 0) (c ξ : QV d) (t : ℕ) :
    ‖BallTheta.lattice F c ξ - ∑ xs ∈ points F c t, (scalar F c ξ xs).exactValue‖ ≤
      eps (t + 1) := by
  have hF : (castMatrix F).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact_mod_cast hf
  obtain ⟨U, hu, hr⟩ := Triangular.triangularize hF
  obtain ⟨hp, he⟩ := axes_eq hu hr
  let R := U * castMatrix F
  let s := (lengths R).reverse
  let C := triangularCenter R (U *ᵥ castVec c) (fun _ => 0)
  let r := √(budget (axes F) t : ℝ)
  let f := fun p : Coeff s => primalTerm (castMatrix F) (castVec c) (castVec ξ) (blockEquiv R p)
  have hs : ∀ h ∈ s, 0 < h := by
    rw [show s = ExactBall.lengths (axes F) from he.symm]
    exact ExactBall.lengths_pos hp
  have hsum : (∑' p, f p) = BallTheta.lattice F c ξ := by
    have hnorm := (Triangular.poisson_lattice hF (castVec c) (castVec ξ)).1
    exact ((blockEquiv R).tsum_eq (primalTerm (castMatrix F) (castVec c) (castVec ξ))).trans
      (Poisson.theta_reindex hF (castVec c) (castVec ξ) hnorm).2
  have hfinite : (∑ xs ∈ points F c t, (scalar F c ξ xs).exactValue) =
      ∑ p ∈ Precision.ball C hs r, f p := by
    rw [points_eq hu hr c t hs, Finset.sum_map]
    refine sum_congr rfl fun p _ => ?_
    rw [scalar_eq]
    exact congrArg (primalTerm (castMatrix F) (castVec c) (castVec ξ))
      (decode_coordinates R p)
  rw [← hsum, hfinite]
  refine (closed_ball_error hs C r f (norm_at hu hr _ _)).trans ?_
  have h := tail_bound hp t
  rw [he] at h
  exact h

end Coordinates

/-- Precision parameter for the integer accumulator of the scalar
evaluator. The cardinality is known after generating the finite ball. -/
def word (t count : ℕ) : ℕ := max (t / 93 + 1) (Nat.clog 2 count / 7 + 1)

theorem word_bounds (t count : ℕ) :
    0 < word t count ∧ count ≤ 2 ^ (7 * word t count) ∧
    t + 1 ≤ 93 * word t count := by
  unfold word
  refine ⟨by omega, (Nat.le_pow_clog (by decide : 1 < 2) count).trans ?_, by omega⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A finite algorithm using rational data only. Materializing the points
makes the precision choice depend on their actual number. -/
def evaluator : BallTheta.Oracle := fun _ F c ξ t =>
  let s := points F c t
  Exponentials.evaluateSum s (scalar F c ξ) (word t s.card)

theorem arithmetic_error (F : QMat d) (c ξ : QV d) (t : ℕ) :
    ‖(∑ xs ∈ points F c t, (scalar F c ξ xs).exactValue) - value (evaluator d F c ξ t)‖ <
      eps (t + 1) := by
  obtain ⟨hw, hc, ht⟩ := word_bounds t (points F c t).card
  exact (Exponentials.evaluateSum_error _ _ hw hc
    (fun xs _ => scalar_valid F c ξ xs _)).trans_le (Precision.eps_anti ht)

/-- Unconditional absolute accuracy for any nonsingular rational basis
and any nonnegative requested bit count. -/
theorem correct : BallTheta.Correct evaluator := by
  intro D F hf c ξ t
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ xs ∈ points F c t, (scalar F c ξ xs).exactValue) _).trans ?_
  refine (add_le_add (truncation_error hf c ξ t) (arithmetic_error F c ξ t).le).trans ?_
  rw [← two_mul]
  simpa only [eps, pow_one] using
    (Precision.scale_eps_le (by omega : 1 + t ≤ t + 1))

variable {p : ℕ}

def solve (g h : (ZMod p)ˣ) : Option ℕ := BallWindowSolve.solveBall g h evaluator

/-- Correctness of the integer-ball solver instantiated with the direct
finite evaluator. No external approximations are parameters of `solve`. -/
theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallWindowSolve.solveBall_of_correct g h correct

end DLog.BallThetaReference
