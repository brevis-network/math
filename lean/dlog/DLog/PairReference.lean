import DLog.PairOracle
import DLog.BallThetaReference

/-!
# Direct evaluation of a rectangular rational theta sum

A rational left inverse bounds the integer coordinates of every point
in the cutoff ball. A wider product Gaussian controls the omitted terms.
The shift need not lie in the column space. This reference implementation
uses an enclosing box and makes no running-time claim for its size.
-/

namespace DLog.PairReference

open Matrix Finset Real
open PairNode (embed vector lattice)
open PairPoisson (point)
open Precision (eps)
open Triangular (Z)
open RationalGeometry (QV)
open BallThetaReference (word word_bounds)

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The left inverse and the energy are computed over ℚ. -/
@[macro_inline] def left (F : Matrix ι (Fin n) ℚ) : Matrix (Fin n) ι ℚ :=
  RationalGeometry.inverse (FastMatrix.tabulate (Fᵀ * F)) * Fᵀ

theorem left_mul {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec) :
    left F * F = 1 := by
  have hp := PosDef.conjTranspose_mul_self F hf
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  rw [left, FastMatrix.tabulate_eq, RationalGeometry.inverse_eq, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hp.isUnit)]

theorem embed_injective {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec) :
    Function.Injective (embed F).mulVec := by
  have h : embed (left F) * embed F = 1 := by
    have he : embed (left F * F) = embed (left F) * embed F := by
      ext i j
      exact RingHom.map_matrix_mul _ _ _ _ (Rat.castHom ℝ)
    rw [← he, left_mul hf]
    ext i j
    simp [embed, Matrix.one_apply]
    split <;> simp
  intro x y he
  have ht := congrArg (embed (left F)).mulVec he
  rwa [mulVec_mulVec, mulVec_mulVec, h, one_mulVec, one_mulVec] at ht

def position (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) : ι → ℚ :=
  F *ᵥ (fun i => (z i : ℚ)) + a

def energy (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) : ℚ :=
  let w := position F a z
  w ⬝ᵥ w

theorem energy_nonneg (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) :
    0 ≤ energy F a z := sum_nonneg fun _ _ => mul_self_nonneg _

/-- Center and common width for the majorizing product Gaussian. -/
structure Plan (n : ℕ) where
  center : QV n
  width : ℕ

def plan (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : Plan n :=
  let L := left F
  let s := ⌈2 * (∑ i, ∑ j, (L i j) ^ 2)⌉₊
  ⟨-(L *ᵥ a), s.sqrt + 1⟩

theorem width_pos (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : 0 < (plan F a).width :=
  Nat.succ_pos _

theorem width_bound (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) :
    2 * (∑ i, ∑ j, (left F i j)^2) ≤ ((plan F a).width : ℚ)^2 := by
  refine (Nat.le_ceil _).trans ?_
  unfold plan
  dsimp only
  exact_mod_cast (Nat.lt_succ_sqrt' _).le

def distance (b : QV n) (z : Z n) : ℚ := ∑ i, ((z i : ℚ) - b i)^2

theorem distance_le {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a : ι → ℚ) (z : Z n) :
    2 * distance (plan F a).center z ≤ ((plan F a).width : ℚ)^2 * energy F a z := by
  have h : left F *ᵥ position F a z =
      (fun i => (z i : ℚ)) - (plan F a).center := by
    rw [position, mulVec_add, mulVec_mulVec, left_mul hf, one_mulVec, plan]
    simp
  have he : energy F a z = ∑ j, (position F a z j)^2 := by
    simp [energy, dotProduct, sq]
  have hd : distance (plan F a).center z =
      ∑ i, ((left F *ᵥ position F a z) i)^2 := by rw [h]; rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (width_bound F a) (energy_nonneg F a z))
  rw [hd, he, mul_assoc, sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    sum_mul_sq_le_sq_mul_sq univ (left F i) (position F a z)) (by norm_num)

def budget (P : Plan n) (t : ℕ) := Nat.clog 2 ((1 + P.width)^n) + (t + 1)

/-- A finite box around the left-inverse image of the negative translation. -/
def region (P : Plan n) (B : ℕ) : Finset (Z n) :=
  Fintype.piFinset fun i => ExactBall.rationalInterval (P.center i) 2 ((P.width : ℚ)^2 * B)

theorem mem_region {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a : ι → ℚ) {B : ℕ} {z : Z n} (he : energy F a z ≤ (B : ℚ)) :
    z ∈ region (plan F a) B := by
  let P := plan F a
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have hi : ((z i : ℚ) - P.center i)^2 ≤ distance P.center z :=
    single_le_sum (f := fun j => ((z j : ℚ) - P.center j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [ExactBall.mem_rationalInterval _ (by norm_num : (0 : ℚ) < 2)]
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℚ) ≤ 2)).trans
    ((distance_le hf a z).trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

/-- Only points inside the closed cutoff ball need scalar evaluations. -/
def points (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (t : ℕ) : Finset (Z n) :=
  let P := plan F a
  let B := budget P t
  (region P B).filter fun z => energy F a z ≤ (B : ℚ)

theorem mem_points {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a : ι → ℚ) (t : ℕ) (z : Z n) :
    z ∈ points F a t ↔ energy F a z ≤ (budget (plan F a) t : ℚ) := by
  rw [points, mem_filter]
  exact and_iff_right_of_imp (mem_region hf a)

def scalar (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) : Exponentials.Scalar :=
  ⟨(1, 0), 1, energy F a z, ξ ⬝ᵥ position F a z⟩

theorem scalar_valid (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) (ℓ : ℕ) :
    (scalar F a ξ z).Valid ℓ := by
  refine ⟨by norm_num [scalar], energy_nonneg F a z, ?_, ?_⟩
  · have h : RationalInput.value (1, 0) = 1 := by
      apply Complex.ext <;> simp [RationalInput.value]
    simpa only [scalar, h, norm_one] using
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 5 * ℓ))
  · simp [scalar, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]

omit [Fintype ι] in
theorem position_eq (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) :
    vector (position F a z) = point (embed F) (vector a) z := by
  have he : vector (F *ᵥ (fun i => (z i : ℚ))) =
      embed F *ᵥ (vector fun i => (z i : ℚ)) := funext ((Rat.castHom ℝ).map_mulVec F _)
  have hv : (vector fun i => (z i : ℚ)) = fun i => (z i : ℝ) := by
    funext i
    simp [vector]
  rw [point, ← hv, ← he]
  funext i
  simp [vector, position]

theorem scalar_eq (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) :
    (scalar F a ξ z).exactValue =
      Poisson.thetaTerm (vector ξ) (point (embed F) (vector a) z) := by
  have h : RationalInput.value (1, 0) = 1 := by
    apply Complex.ext <;> simp [RationalInput.value]
  have hd (x y : ι → ℚ) : ((x ⬝ᵥ y : ℚ) : ℝ) = vector x ⬝ᵥ vector y :=
    (Rat.castHom ℝ).map_dotProduct x y
  simp only [scalar, energy, Exponentials.Scalar.exactValue, h, Rat.cast_one, sqrt_one,
    inv_one, Complex.ofReal_one, one_mul, hd, position_eq, Poisson.thetaTerm, Poisson.e]
  rw [← Complex.ofReal_ratCast, hd, position_eq]

theorem norm_scalar (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) :
    ‖(scalar F a ξ z).exactValue‖ = exp (-π * (energy F a z : ℝ)) := by
  have hd (x y : ι → ℚ) : ((x ⬝ᵥ y : ℚ) : ℝ) = vector x ⬝ᵥ vector y :=
    (Rat.castHom ℝ).map_dotProduct x y
  rw [scalar_eq, Poisson.thetaTerm, norm_mul, Poisson.norm_e, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, energy, hd, position_eq]

private theorem exp_neg_le (j : ℕ) : exp (-(j : ℝ)) ≤ eps j := by
  rw [Real.exp_neg, eps, one_div, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity)]
  have h := Real.exp_nat_mul 1 j
  rw [mul_one] at h
  rw [h]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le j

/-- A wider Gaussian that dominates the exact terms and their tails. -/
noncomputable def majorant (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) : ℝ :=
  exp (-π * (energy F a z : ℝ) / 2)

theorem majorant_pos (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) :
    0 < majorant F a z := exp_pos _

theorem majorant_le {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a : ι → ℚ) (z : Z n) :
    let P := plan F a
    majorant F a z ≤ Poisson.sample (fun _ => (P.width : ℝ)) (vector P.center) z := by
  intro P
  have hw : 0 < (P.width : ℝ) := by exact_mod_cast width_pos F a
  have hd : 2 * (distance P.center z : ℝ) ≤
      (P.width : ℝ)^2 * (energy F a z : ℝ) := by exact_mod_cast distance_le hf a z
  have hx : (distance P.center z : ℝ) =
      ∑ i, ((z i : ℝ) - vector P.center i)^2 := by simp [distance, vector]
  rw [hx] at hd
  rw [majorant, Poisson.sample, Poisson.gauss, Real.exp_le_exp, mul_div_assoc]
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr Real.pi_pos.le)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  simp only [div_pow, ← sum_div, ← mul_div_assoc, div_le_iff₀ (pow_pos hw 2)]
  exact hd.trans_eq (mul_comm _ _)

theorem sum_majorant {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a : ι → ℚ) :
    Summable (majorant F a) ∧
    (∑' z, majorant F a z) ≤ (((1 + (plan F a).width : ℕ)^n : ℕ) : ℝ) := by
  let P := plan F a
  have hw : ∀ _ : Fin n, 0 < (P.width : ℝ) := fun _ => by exact_mod_cast width_pos F a
  have hs := (Poisson.hasSum_sample hw (vector P.center)).summable
  have hm := hs.of_nonneg_of_le (fun z => (majorant_pos F a z).le) (majorant_le hf a)
  refine ⟨hm, (hm.tsum_le_tsum (majorant_le hf a) hs).trans ?_⟩
  simpa [P] using Poisson.mass_sample hw (vector P.center)

/-- Each omitted term is dominated by a fixed Gaussian in integer coordinates. -/
theorem outside_le {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a ξ : ι → ℚ) (t : ℕ) (z : Z n) (hz : z ∉ points F a t) :
    let P := plan F a
    ‖(scalar F a ξ z).exactValue‖ ≤ eps (budget P t) *
      Poisson.sample (fun _ => (P.width : ℝ)) (vector P.center) z := by
  intro P
  have he : (budget P t : ℝ) ≤ (energy F a z : ℝ) := by
    rw [mem_points hf] at hz
    exact_mod_cast (le_of_not_ge hz)
  refine le_trans ?_ (mul_le_mul (exp_neg_le (budget P t)) (majorant_le hf a z)
    (majorant_pos F a z).le (Precision.eps_pos _).le)
  rw [norm_scalar, majorant, ← exp_add, exp_le_exp]
  have hp : 0 ≤ (energy F a z : ℝ) := by exact_mod_cast energy_nonneg F a z
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp]

private theorem envelope_bound {P : Plan n} (hp : 0 < P.width) (t : ℕ) :
    let g := fun z => eps (budget P t) *
      Poisson.sample (fun _ => (P.width : ℝ)) (vector P.center) z
    Summable g ∧ (∑' z, g z) ≤ eps (t + 1) := by
  intro g
  have hw : ∀ _ : Fin n, 0 < (P.width : ℝ) := fun _ => by exact_mod_cast hp
  refine ⟨(Poisson.hasSum_sample hw (vector P.center)).summable.mul_left _, ?_⟩
  have hm : (∏ _ : Fin n, (1 + (P.width : ℝ))) ≤ (2 : ℝ)^Nat.clog 2 ((1 + P.width)^n) := by
    rw [prod_const, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((1 + P.width)^n)
  unfold g
  rw [tsum_mul_left, mul_comm]
  exact (mul_le_mul_of_nonneg_right ((Poisson.mass_sample hw _).trans hm)
    (Precision.eps_pos _).le).trans_eq (Precision.scale_eps rfl)

private theorem tail_bound {α : Type} (s : Finset α) (f : α → ℂ) {g : α → ℝ}
    (hg : Summable g) (hp : ∀ x, 0 ≤ g x) (ho : ∀ x, x ∉ s → ‖f x‖ ≤ g x) :
    Summable (fun x => ‖f x‖) ∧ ‖(∑' x, f x) - ∑ x ∈ s, f x‖ ≤ ∑' x, g x := by
  classical
  let k := fun x => if x ∈ s then f x else 0
  have hk : Summable k := by
    apply summable_of_hasFiniteSupport
    exact s.finite_toSet.subset fun x hx => by
      by_contra h
      exact hx (if_neg h)
  have hsum : (∑' x, k x) = ∑ x ∈ s, f x := by
    rw [tsum_eq_sum (s := s) (fun x hx => if_neg hx)]
    exact sum_congr rfl fun _ hx => if_pos hx
  have hdiff (x : α) : ‖f x - k x‖ ≤ g x := by
    by_cases hx : x ∈ s
    · simpa only [k, if_pos hx, sub_self, norm_zero] using hp x
    · simpa only [k, if_neg hx, sub_zero] using ho x hx
  have hs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
  have hf : Summable f := (hs.of_norm.add hk).congr fun x => sub_add_cancel (f x) (k x)
  rw [← hsum, ← hf.tsum_sub hk]
  exact ⟨hf.norm, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hdiff hg)⟩

/-- Absolute convergence on the actual lattice and the cutoff error. -/
theorem truncation_error {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a ξ : ι → ℚ) (t : ℕ) :
    Summable (fun w : Set.range (point (embed F) (vector a)) =>
      ‖Poisson.thetaTerm (vector ξ) w.val‖) ∧
    ‖lattice F a ξ - ∑ z ∈ points F a t, (scalar F a ξ z).exactValue‖ ≤ eps (t + 1) := by
  obtain ⟨hg, hb⟩ := envelope_bound (P := plan F a) (width_pos F a) t
  obtain ⟨hs, hh⟩ := tail_bound (points F a t) (fun z => (scalar F a ξ z).exactValue) hg
    (fun _ => mul_nonneg (Precision.eps_pos _).le (Poisson.sample_pos _ _ _).le)
    (outside_le hf a ξ t)
  simp_rw [scalar_eq] at hs hh
  obtain ⟨ht, he⟩ := PairPoisson.theta_reindex (embed_injective hf) (vector a) (vector ξ) hs
  refine ⟨ht, ?_⟩
  rw [PairNode.lattice, ← he]
  simp_rw [scalar_eq]
  exact hh.trans hb

/-- Evaluate only the finitely many points needed for the prescribed precision. -/
def evaluate (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (t : ℕ) : ℚ × ℚ :=
  let s := points F a t
  Exponentials.evaluateSum s (scalar F a ξ) (word t s.card)

theorem evaluate_error {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (a ξ : ι → ℚ) (t : ℕ) :
    ‖BallInterpolation.value (evaluate F a ξ t) - lattice F a ξ‖ ≤ eps t := by
  obtain ⟨hw, hc, ht⟩ := word_bounds t (points F a t).card
  have hs := Exponentials.evaluateSum_error (points F a t) (scalar F a ξ) hw hc
    (fun z _ => scalar_valid F a ξ z _)
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ z ∈ points F a t, (scalar F a ξ z).exactValue) _).trans ?_
  refine (add_le_add (truncation_error hf a ξ t).2 (hs.le.trans (Precision.eps_anti ht))).trans ?_
  rw [← two_mul]
  simpa only [pow_one] using (Precision.scale_eps_le (by omega : 1 + t ≤ t + 1))

section Columns

variable {κ : Type} [Fintype κ]

omit [Fintype ι] in
theorem reorder_injective {F : Matrix ι κ ℚ} (hf : Function.Injective F.mulVec) (r : Fin n ≃ κ) :
    Function.Injective (F.submatrix id r).mulVec := by
  intro x y h
  rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv, Function.comp_id, Function.comp_id] at h
  funext i
  simpa using congrFun (hf h) (r i)

theorem reorder_lattice (F : Matrix ι κ ℚ) (r : Fin n ≃ κ) (a ξ : ι → ℚ) :
    lattice (F.submatrix id r) a ξ = lattice F a ξ := by
  have hp (z : Z n) :
      point (embed (F.submatrix id r)) (vector a) z =
        point (embed F) (vector a) (z ∘ r.symm) := by
    change (embed F).submatrix id r *ᵥ (fun i => (z i : ℝ)) + _ = _
    rw [submatrix_mulVec_equiv]
    rfl
  have hr : Set.range (point (embed (F.submatrix id r)) (vector a)) =
      Set.range (point (embed F) (vector a)) := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (hp z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z ∘ r, by rw [hp]; simp [Function.comp_def]⟩
  unfold PairNode.lattice PairPoisson.theta
  rw [hr]

end Columns

/-- The sum-indexed block columns are concatenated before computing the left inverse. -/
def evaluator : PairOracle.Oracle := fun _ _ _ F a ξ t =>
  evaluate (F.submatrix id finSumFinEquiv.symm) a ξ t

/-- A reference implementation for arbitrary rectangular lattice calls. -/
theorem correct : PairOracle.Correct evaluator := by
  intro k d m F hf a ξ t
  exact (reorder_lattice F finSumFinEquiv.symm a ξ) ▸
    evaluate_error (reorder_injective hf finSumFinEquiv.symm) a ξ t

end DLog.PairReference
