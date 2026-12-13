import Mathlib
import DLog.Poisson

/-!
# Poisson summation in the coordinates of an ordered lattice basis

The first coordinate is transformed first. The resulting shear in the
remaining frequency is essential for both the dual lattice and its phase.
The summability statements are uniform over all translations.
-/

noncomputable section

namespace DLog.Triangular

open Matrix Real DLog.Poisson

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Z (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- An upper triangular basis in orthonormal coordinates. -/
structure Positive (A : Mat n) : Prop where
  upper : A.IsUpperTriangular
  diag : ∀ i, 0 < A i i

theorem Positive.det_pos {A : Mat n} (h : Positive A) : 0 < A.det := by
  rw [det_of_isUpperTriangular h.upper]
  exact Finset.prod_pos fun i _ => h.diag i

def point (A : Mat n) (z : Z n) : V n := A *ᵥ (fun i => (z i : ℝ))

/-- The dual point is the unique solution of `Aᵀ *ᵥ u = w`. -/
def dual (A : Mat n) : Z n → V n := point (Aᵀ)⁻¹

def weight (x : V n) : ℝ := exp (-π * (x ⬝ᵥ x))

theorem weight_pos (x : V n) : 0 < weight x := exp_pos _

private def minor (A : Mat (n+1)) : Mat n := A.submatrix Fin.succ Fin.succ
private def row (A : Mat (n+1)) : V n := fun j => A 0 j.succ
private def shear (A : Mat (n+1)) : V n := ((minor A)ᵀ)⁻¹ *ᵥ row A
private def split (n : ℕ) : ℤ × Z n ≃ Z (n+1) :=
  Fin.consEquiv (fun _ => ℤ)

private theorem Positive.minor_pos {A : Mat (n+1)} (h : Positive A) :
    Positive (minor A) :=
  ⟨fun {_ _} hij => h.upper (Fin.succ_lt_succ_iff.mpr hij), fun i => h.diag i.succ⟩

private theorem Positive.det_step {A : Mat (n+1)} (h : Positive A) :
    A.det = A 0 0 * (minor A).det := by
  rw [det_of_isUpperTriangular h.upper, Fin.prod_univ_succ,
    det_of_isUpperTriangular h.minor_pos.upper]
  rfl

private theorem Positive.solve {A : Mat n} (h : Positive A) (x : V n) :
    Aᵀ *ᵥ (Aᵀ)⁻¹ *ᵥ x = x := by
  have hd : IsUnit Aᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr h.det_pos.ne'
  rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]

private theorem shear_dot {A : Mat (n+1)} (h : Positive A) (z : Z n) :
    shear A ⬝ᵥ point (minor A) z = row A ⬝ᵥ (fun i => (z i : ℝ)) := by
  rw [point, dotProduct_mulVec, ← mulVec_transpose, shear, h.minor_pos.solve]

private theorem point_split {A : Mat (n+1)} (h : Positive A) (r : ℤ) (z : Z n) :
    point A (split n (r, z)) =
      vecCons (A 0 0 * r + shear A ⬝ᵥ point (minor A) z) (point (minor A) z) := by
  rw [shear_dot h]
  funext i
  cases i using Fin.cases with
  | zero =>
    change (∑ j, A 0 j * ((Fin.cons (α := fun _ => ℤ) r z j : ℤ) : ℝ)) = _
    rw [Fin.sum_univ_succ]
    simp [row, dotProduct]
  | succ i =>
    change (∑ j, A i.succ j * ((Fin.cons (α := fun _ => ℤ) r z j : ℤ) : ℝ)) = _
    have hi : A i.succ 0 = 0 := h.upper (Fin.succ_pos i)
    rw [Fin.sum_univ_succ, hi]
    simp [point, minor, mulVec, dotProduct]

private theorem transpose_cons {A : Mat (n+1)} (h : Positive A) (x : ℝ) (v : V n) :
    Aᵀ *ᵥ vecCons x v =
      vecCons (A 0 0 * x) (x • row A + (minor A)ᵀ *ᵥ v) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have hz (j : Fin n) : A j.succ 0 = 0 := h.upper (Fin.succ_pos j)
    simp [mulVec, dotProduct, Fin.sum_univ_succ, hz]
  | succ i =>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, row, minor, mul_comm]

private theorem dual_split {A : Mat (n+1)} (h : Positive A) (r : ℤ) (z : Z n) :
    dual A (split n (r, z)) =
      vecCons (r / A 0 0) (dual (minor A) z - (r / A 0 0) • shear A) := by
  have hd : IsUnit Aᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnit_iff_ne_zero.mpr h.det_pos.ne'
  apply mulVec_injective_of_isUnit hd
  rw [dual, point, h.solve, transpose_cons h, mul_div_cancel₀ _ (h.diag 0).ne',
    mulVec_sub, mulVec_smul, shear, h.minor_pos.solve, dual, point, h.minor_pos.solve,
    add_sub_cancel]
  funext i
  cases i using Fin.cases <;> simp [split]

private theorem cons_add (a : ℝ) (x : V n) (b : V (n+1)) :
    vecCons a x + b = vecCons (a + b 0) (x + vecTail b) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem cons_sub (a : ℝ) (x : V n) (b : V (n+1)) :
    vecCons a x - b = vecCons (a - b 0) (x - vecTail b) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem weight_cons (a : ℝ) (x : V n) :
    weight (vecCons a x) = exp (-π * a^2) * weight x := by
  rw [weight, weight, cons_dotProduct_cons, mul_add, exp_add, sq]

/-- A nonnegative summable family with a quantitative mass bound. -/
structure Mass {α : Type} (f : α → ℝ) (B : ℝ) : Prop where
  nn : ∀ a, 0 ≤ f a
  summable : Summable f
  bound : (∑' a, f a) ≤ B

section Mass

variable {α β : Type} {f : α → ℝ} {B C : ℝ}

private theorem Mass.reindex {g : β → ℝ} (h : Mass g B) (e : β ≃ α)
    (hfg : ∀ b, f (e b) = g b) : Mass f B := by
  have he : f ∘ e = g := funext hfg
  refine ⟨fun a => ?_, e.summable_iff.mp (by rw [he]; exact h.summable), ?_⟩
  · simpa only [← hfg, e.apply_symm_apply] using h.nn (e.symm a)
  · rw [← e.tsum_eq f, tsum_congr hfg]
    exact h.bound

/-- A uniform bound for each fiber suffices, even if its center depends
on the outer index. -/
theorem Mass.fiber [Nonempty α] {g : α → β → ℝ} (hf : Mass f B) (hg : ∀ a, Mass (g a) C) :
    Mass (fun p : α × β => f p.1 * g p.1 p.2) (B * C) := by
  have hn (p : α × β) : 0 ≤ f p.1 * g p.1 p.2 :=
    mul_nonneg (hf.nn p.1) ((hg p.1).nn p.2)
  have hm (a : α) : (∑' b, f a * g a b) ≤ f a * C := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hg a).bound (hf.nn a)
  have ht := hf.summable.mul_right C
  have hs : Summable (fun a => ∑' b, f a * g a b) :=
    Summable.of_nonneg_of_le (fun a => tsum_nonneg fun b => hn (a, b)) hm ht
  have hp : Summable (fun p : α × β => f p.1 * g p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : α × β => f p.1 * g p.1 p.2) hn).mpr
      ⟨fun a => (hg a).summable.mul_left (f a), hs⟩
  refine ⟨hn, hp, ?_⟩
  rw [hp.tsum_prod]
  refine (hs.tsum_le_tsum hm ht).trans ?_
  rw [tsum_mul_right]
  obtain ⟨a⟩ := ‹Nonempty α›
  exact mul_le_mul_of_nonneg_right hf.bound ((tsum_nonneg (hg a).nn).trans (hg a).bound)

private theorem mass_one {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Mass (fun z : ℤ => exp (-π * (s * z + c)^2)) (1 + s⁻¹) :=
  ⟨fun _ => (exp_pos _).le, summable_g hs c, mass_g hs c⟩

private theorem mass_recip {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Mass (fun z : ℤ => exp (-π * (z / s + c)^2)) (1 + s) := by
  simpa only [inv_inv, div_eq_inv_mul] using mass_one (inv_pos.mpr hs) c

end Mass

private theorem mass_zero (x : Z 0 → V 0) :
    Mass (fun z => weight (x z)) 1 := by
  have he (z : Z 0) : weight (x z) = 1 := by simp [weight, dotProduct]
  refine ⟨fun _ => (weight_pos _).le, (hasSum_fintype _).summable, ?_⟩
  simp [tsum_fintype, he]

/-- Uniform mass estimate for every translate of the primal lattice. -/
theorem mass_point {A : Mat n} (h : Positive A) (c : V n) :
    Mass (fun z => weight (point A z + c)) (∏ i, (1 + (A i i)⁻¹)) := by
  induction n with
  | zero =>
    rw [Finset.prod_of_isEmpty]
    exact mass_zero _
  | succ n ih =>
    rw [Fin.prod_univ_succ, mul_comm]
    have hp := ih h.minor_pos (vecTail c)
    have hs (z : Z n) := mass_one (h.diag 0) (shear A ⬝ᵥ point (minor A) z + c 0)
    refine (hp.fiber hs).reindex ((Equiv.prodComm _ _).trans (split n)) ?_
    rintro ⟨z, r⟩
    change weight (point A (split n (r, z)) + c) = _
    rw [point_split h, cons_add, weight_cons, add_assoc, mul_comm]

/-- Uniform mass estimate for the dual. The triangular order is reversed. -/
theorem mass_dual {A : Mat n} (h : Positive A) (c : V n) :
    Mass (fun w => weight (dual A w + c)) (∏ i, (1 + A i i)) := by
  induction n with
  | zero =>
    rw [Finset.prod_of_isEmpty]
    exact mass_zero _
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have hp := mass_recip (h.diag 0) (c 0)
    have hs (r : ℤ) := ih h.minor_pos (vecTail c - (r / A 0 0) • shear A)
    refine (hp.fiber hs).reindex (split n) ?_
    rintro ⟨r, z⟩
    rw [dual_split h, cons_add, weight_cons, sub_add_eq_add_sub, add_sub_assoc]

/-- A complex weight with real phase measured in turns. -/
def wave (x : V n) (t : ℝ) : ℂ := (weight x : ℂ) * e t

@[simp] theorem norm_wave (x : V n) (t : ℝ) : ‖wave x t‖ = weight x := by
  rw [wave, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weight_pos _)]

def primalTerm (A : Mat n) (c ν : V n) (z : Z n) : ℂ :=
  wave (point A z + c) (ν ⬝ᵥ (point A z + c))

def dualTerm (A : Mat n) (c ν : V n) (w : Z n) : ℂ :=
  wave (dual A w - ν) (dual A w ⬝ᵥ c)

theorem summable_primalTerm {A : Mat n} (h : Positive A) (c ν : V n) :
    Summable (primalTerm A c ν) := by
  apply Summable.of_norm
  simp only [primalTerm, norm_wave]
  exact (mass_point h c).summable

theorem summable_dualTerm {A : Mat n} (h : Positive A) (c ν : V n) :
    Summable (dualTerm A c ν) := by
  apply Summable.of_norm
  simp only [dualTerm, norm_wave, sub_eq_add_neg]
  exact (mass_dual h (-ν)).summable

private theorem wave_cons (a : ℝ) (x : V n) (t u : ℝ) :
    wave (vecCons a x) (t + u) = (g a * e t) * wave x u := by
  rw [wave, weight_cons, Complex.ofReal_mul, e_add, g, wave]
  ring

private def center (A : Mat (n+1)) (c : V (n+1)) (z : Z n) :=
  shear A ⬝ᵥ point (minor A) z + c 0

private def freq (A : Mat (n+1)) (ν : V (n+1)) (r : ℤ) :=
  vecTail ν + (r / A 0 0) • shear A

private def factor (A : Mat (n+1)) (c ν : V (n+1)) (r : ℤ) :=
  g (r / A 0 0 - ν 0) * e (r / A 0 0 * (c 0 - shear A ⬝ᵥ vecTail c))

private theorem primal_split {A : Mat (n+1)} (h : Positive A) (c ν : V (n+1))
    (r : ℤ) (z : Z n) :
    primalTerm A c ν (split n (r, z)) =
      (g (A 0 0 * r + center A c z) * e (ν 0 * (A 0 0 * r + center A c z))) *
        primalTerm (minor A) (vecTail c) (vecTail ν) z := by
  rw [primalTerm, point_split h, cons_add, dotProduct_cons, wave_cons, add_assoc]
  rfl

private theorem dualTerm_split {A : Mat (n+1)} (h : Positive A) (c ν : V (n+1))
    (r : ℤ) (z : Z n) :
    dualTerm A c ν (split n (r, z)) =
      factor A c ν r * dualTerm (minor A) (vecTail c) (freq A ν r) z := by
  rw [dualTerm, dual_split h, cons_sub, cons_dotProduct]
  have hx : dual (minor A) z - (r / A 0 0) • shear A - vecTail ν =
      dual (minor A) z - freq A ν r := by
    rw [freq, sub_sub, add_comm ((r / A 0 0) • shear A)]
  have ht : r / A 0 0 * vecHead c +
        (dual (minor A) z - (r / A 0 0) • shear A) ⬝ᵥ vecTail c =
      r / A 0 0 * (c 0 - shear A ⬝ᵥ vecTail c) + dual (minor A) z ⬝ᵥ vecTail c := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, vecHead]
    ring
  rw [hx, ht, wave_cons]
  rfl

/-- Transfer the shear into the remaining modulation. The correction
`- (r / A 0 0) * (shear A ⬝ᵥ vecTail c)` is kept in `factor`. -/
private theorem mixed_split (A : Mat (n+1)) (c ν : V (n+1)) (r : ℤ) (z : Z n) :
    (g (r / A 0 0 - ν 0) * e (r / A 0 0 * center A c z)) *
        primalTerm (minor A) (vecTail c) (vecTail ν) z =
      factor A c ν r * primalTerm (minor A) (vecTail c) (freq A ν r) z := by
  have ht : r / A 0 0 * center A c z +
        vecTail ν ⬝ᵥ (point (minor A) z + vecTail c) =
      r / A 0 0 * (c 0 - shear A ⬝ᵥ vecTail c) +
        freq A ν r ⬝ᵥ (point (minor A) z + vecTail c) := by
    rw [center, freq, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_add (shear A)]
    ring
  unfold primalTerm wave factor
  rw [mul_mul_mul_comm, ← e_add, ht, e_add, mul_mul_mul_comm]

private theorem summable_mixed {A : Mat (n+1)} (h : Positive A) (c ν : V (n+1)) :
    Summable (Function.uncurry (fun r : ℤ => fun z : Z n =>
      factor A c ν r * primalTerm (minor A) (vecTail c) (freq A ν r) z)) := by
  apply Summable.of_norm
  simp only [Function.uncurry, factor, primalTerm, norm_mul, norm_g, norm_e,
    mul_one, norm_wave, sub_eq_add_neg]
  have hs := mass_recip (h.diag 0) (-ν 0)
  have ht := mass_point h.minor_pos (vecTail c)
  have hp := hs.summable.mul_of_nonneg ht.summable hs.nn ht.nn
  exact hp

private theorem transform_head {A : Mat (n+1)} (h : Positive A) (c ν : V (n+1))
    (z : Z n) :
    (∑' r : ℤ, primalTerm A c ν (split n (r, z))) =
      (A 0 0 : ℂ)⁻¹ * (∑' r : ℤ,
        factor A c ν r * primalTerm (minor A) (vecTail c) (freq A ν r) z) := by
  simp_rw [primal_split h, tsum_mul_right, poisson_one (h.diag 0)]
  rw [mul_assoc, ← tsum_mul_right]
  exact congrArg _ (tsum_congr fun r => mixed_split A c ν r z)

private theorem primal_tsum {A : Mat (n+1)} (h : Positive A) (c ν : V (n+1)) :
    (∑' z, primalTerm A c ν z) = (A 0 0 : ℂ)⁻¹ *
      (∑' r : ℤ, factor A c ν r *
        ∑' z, primalTerm (minor A) (vecTail c) (freq A ν r) z) := by
  let E := (Equiv.prodComm (Z n) ℤ).trans (split n)
  have hs := E.summable_iff.mpr (summable_primalTerm h c ν)
  rw [← E.tsum_eq, ← Function.comp_def (primalTerm A c ν) E, hs.tsum_prod]
  change (∑' z : Z n, ∑' r : ℤ, primalTerm A c ν (split n (r, z))) = _
  simp_rw [transform_head h, tsum_mul_left]
  rw [(summable_mixed h c ν).tsum_comm]
  simp_rw [tsum_mul_left]

private theorem dual_tsum {A : Mat (n+1)} (h : Positive A) (c ν : V (n+1)) :
    (∑' w, dualTerm A c ν w) = ∑' r : ℤ, factor A c ν r *
      ∑' w, dualTerm (minor A) (vecTail c) (freq A ν r) w := by
  have hs := (split n).summable_iff.mpr (summable_dualTerm h c ν)
  rw [← (split n).tsum_eq, ← Function.comp_def (dualTerm A c ν) (split n), hs.tsum_prod]
  simp only [Function.comp_apply, dualTerm_split h, tsum_mul_left]

/-- Poisson summation for a translated and modulated Gaussian in arbitrary
dimension, in an orthonormal frame with positive upper triangular basis.
Dimension zero contributes exactly one. -/
theorem poisson {A : Mat n} (h : Positive A) (c ν : V n) :
    (∑' z, primalTerm A c ν z) = (A.det : ℂ)⁻¹ * ∑' w, dualTerm A c ν w := by
  induction n with
  | zero =>
    simp [tsum_fintype, primalTerm, dualTerm, wave, weight, dotProduct]
  | succ n ih =>
    rw [primal_tsum h, dual_tsum h, h.det_step, Complex.ofReal_mul, mul_inv]
    simp_rw [ih h.minor_pos, mul_left_comm _ ((minor A).det : ℂ)⁻¹, tsum_mul_left]
    rw [mul_assoc]

section QR

open InnerProductSpace Module
open scoped RealInnerProductSpace

private theorem gs_diag_nonneg (f : Fin n → EuclideanSpace ℝ (Fin n))
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n)) (i : Fin n) :
    0 ≤ ⟪gramSchmidtOrthonormalBasis hd f i, f i⟫ := by
  by_cases hi : gramSchmidtNormed ℝ f i = 0
  · rw [inner_gramSchmidtOrthonormalBasis_eq_zero hd hi]
  rw [gramSchmidtOrthonormalBasis_apply hd hi, gramSchmidtNormed, real_inner_smul_left,
    gramSchmidt_def'' ℝ f i, inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  rw [Finset.sum_eq_zero]
  · change 0 ≤ ‖gramSchmidt ℝ f i‖⁻¹ * (‖gramSchmidt ℝ f i‖ ^ 2 + 0)
    positivity
  · intro j hj
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hj).ne', mul_zero]

private theorem abs_det_orthogonal {U : Mat n} (hu : Uᵀ * U = 1) : |U.det| = 1 := by
  have hdet := congrArg Matrix.det hu
  rw [det_mul, det_transpose, det_one] at hdet
  simpa only [abs_one] using (abs_eq_iff_mul_self_eq (a := U.det) (b := 1)).mpr
    (by rw [hdet, one_mul])

/-- Rotate the columns of any nonsingular matrix into ordered
Gram–Schmidt coordinates. -/
theorem triangularize {A : Mat n} (ha : A.det ≠ 0) :
    ∃ U : Mat n, Uᵀ * U = 1 ∧ Positive (U * A) := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (A.col j)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := gramSchmidtOrthonormalBasis hd f
  let U : Mat n := of (fun i j => b i j)
  have hu : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hu' : Uᵀ * U = 1 := mul_eq_one_comm.mp hu
  have hentry (i j) : (U * A) i j = ⟪b i, f j⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have htri : (U * A).IsUpperTriangular := by
    intro i j hij
    rw [hentry]
    exact gramSchmidtOrthonormalBasis_inv_triangular hd f hij
  have hdet : (U * A).det ≠ 0 := by
    rw [det_mul]
    have hu0 : U.det ≠ 0 := by
      intro h
      have := abs_det_orthogonal hu'
      simp [h] at this
    exact mul_ne_zero hu0 ha
  rw [det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff] at hdet
  refine ⟨U, hu', htri, fun i => lt_of_le_of_ne ?_ (hdet i (Finset.mem_univ i)).symm⟩
  rw [hentry]
  exact gs_diag_nonneg f hd i

end QR

theorem dual_spec {A : Mat n} (ha : A.det ≠ 0) (w : Z n) :
    Aᵀ *ᵥ dual A w = fun i => (w i : ℝ) := by
  have hd : IsUnit Aᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr ha
  rw [dual, point, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]

theorem pairing {A : Mat n} (ha : A.det ≠ 0) (w z : Z n) :
    dual A w ⬝ᵥ point A z = ((∑ i, w i * z i : ℤ) : ℝ) := by
  rw [point, dotProduct_mulVec, ← mulVec_transpose, dual_spec ha, dotProduct]
  push_cast
  rfl

private theorem rotate_dot {U : Mat n} (hu : Uᵀ * U = 1) (x y : V n) :
    U *ᵥ x ⬝ᵥ U *ᵥ y = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]

private theorem rotate_weight {U : Mat n} (hu : Uᵀ * U = 1) (x : V n) :
    weight (U *ᵥ x) = weight x := by
  rw [weight, weight, rotate_dot hu]

private theorem rotate_point (U A : Mat n) (z : Z n) :
    point (U * A) z = U *ᵥ point A z := by
  rw [point, point, mulVec_mulVec]

private theorem rotate_dual {A U : Mat n} (ha : A.det ≠ 0)
    (hu : Uᵀ * U = 1) (hr : Positive (U * A)) (w : Z n) :
    dual (U * A) w = U *ᵥ dual A w := by
  have hd : IsUnit (U * A)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnit_iff_ne_zero.mpr hr.det_pos.ne'
  apply mulVec_injective_of_isUnit hd
  rw [dual_spec hr.det_pos.ne', transpose_mul, ← mulVec_mulVec,
    mulVec_mulVec _ Uᵀ U, hu, one_mulVec, dual_spec ha]

/-- Uniform convergence bounds in arbitrary coordinates. -/
theorem mass_lattice {A : Mat n} (ha : A.det ≠ 0) :
    ∃ B C : ℝ, (∀ c : V n, Mass (fun z => weight (point A z + c)) B) ∧
      (∀ c : V n, Mass (fun w => weight (dual A w + c)) C) := by
  obtain ⟨U, hu, hr⟩ := triangularize ha
  refine ⟨∏ i, (1 + ((U * A) i i)⁻¹), ∏ i, (1 + (U * A) i i), ?_, ?_⟩
  · intro c
    simpa only [rotate_point, ← mulVec_add, rotate_weight hu] using mass_point hr (U *ᵥ c)
  · intro c
    simpa only [rotate_dual ha hu hr, ← mulVec_add, rotate_weight hu] using mass_dual hr (U *ᵥ c)

/-- Lattice Poisson summation for every nonsingular real matrix, including
orientation-reversing bases. Both series converge absolutely. -/
theorem poisson_lattice {A : Mat n} (ha : A.det ≠ 0) (c ν : V n) :
    Summable (fun z => ‖primalTerm A c ν z‖) ∧
    Summable (fun w => ‖dualTerm A c ν w‖) ∧
    (∑' z, primalTerm A c ν z) = ((|A.det| : ℝ) : ℂ)⁻¹ * ∑' w, dualTerm A c ν w := by
  obtain ⟨U, hu, hr⟩ := triangularize ha
  have hdet : (U * A).det = |A.det| := by
    calc
      _ = |(U * A).det| := (abs_of_pos hr.det_pos).symm
      _ = _ := by rw [det_mul, abs_mul, abs_det_orthogonal hu, one_mul]
  have hp : primalTerm (U * A) (U *ᵥ c) (U *ᵥ ν) = primalTerm A c ν := by
    funext z
    simp only [primalTerm, wave, rotate_point, ← mulVec_add, rotate_weight hu, rotate_dot hu]
  have ht : dualTerm (U * A) (U *ᵥ c) (U *ᵥ ν) = dualTerm A c ν := by
    funext w
    simp only [dualTerm, wave, rotate_dual ha hu hr, ← mulVec_sub, rotate_weight hu,
      rotate_dot hu]
  rw [← hp, ← ht, ← hdet]
  exact ⟨(summable_primalTerm hr _ _).norm, (summable_dualTerm hr _ _).norm, poisson hr _ _⟩

section Partial

variable {m : ℕ}

/-- The prefix part of the chosen representative may depend on the suffix
index in an arbitrary way. -/
def before (A : Mat n) (B : Mat m) (a : Z m → V n) (b : V m)
    (ξ : V n) (η : V m) (p : Z m × Z n) : ℂ :=
  primalTerm B b η p.1 * primalTerm A (a p.1) ξ p.2

/-- Here `q = Qt`, `a p.1 = Pt`, `u` is the prefix dual point and `ξ` is
the prefix frequency. The phase retains the coupling `u ⬝ᵥ a p.1`. -/
def after (A : Mat n) (B : Mat m) (a : Z m → V n) (b : V m)
    (ξ : V n) (η : V m) (p : Z m × Z n) : ℂ :=
  let q := point B p.1 + b
  let u := dual A p.2
  (exp (-π * (q ⬝ᵥ q + (u - ξ) ⬝ᵥ (u - ξ))) : ℂ) * e (η ⬝ᵥ q + u ⬝ᵥ a p.1)

theorem after_eq (A : Mat n) (B : Mat m) (a : Z m → V n) (b : V m)
    (ξ : V n) (η : V m) (p : Z m × Z n) :
    after A B a b ξ η p = primalTerm B b η p.1 * dualTerm A (a p.1) ξ p.2 := by
  unfold after primalTerm dualTerm wave weight
  dsimp
  rw [mul_add, exp_add, Complex.ofReal_mul, e_add, mul_mul_mul_comm]

/-- Transform only the prefix. Absolute summability is joint, before and
after the transformation. The bound is independent of every shift `a z`. -/
theorem partial_poisson {A : Mat n} {B : Mat m} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (a : Z m → V n) (b : V m) (ξ : V n) (η : V m) :
    Summable (fun p => ‖before A B a b ξ η p‖) ∧
    Summable (fun p => ‖after A B a b ξ η p‖) ∧
    (∑' p, before A B a b ξ η p) =
      ((|A.det| : ℝ) : ℂ)⁻¹ * ∑' z, ∑' w, after A B a b ξ η (z, w) := by
  obtain ⟨_, _, hA, hA'⟩ := mass_lattice ha
  obtain ⟨_, _, hB, _⟩ := mass_lattice hb
  have hl : Summable (fun p => ‖before A B a b ξ η p‖) := by
    simp only [before, norm_mul, primalTerm, norm_wave]
    exact ((hB b).fiber fun z => hA (a z)).summable
  have hr : Summable (fun p => ‖after A B a b ξ η p‖) := by
    simp only [after_eq, norm_mul, primalTerm, dualTerm, norm_wave, sub_eq_add_neg]
    exact ((hB b).fiber fun _ => hA' (-ξ)).summable
  refine ⟨hl, hr, ?_⟩
  rw [hl.of_norm.tsum_prod]
  simp_rw [before, after_eq, tsum_mul_left, fun z => (poisson_lattice ha (a z) ξ).2.2,
    mul_left_comm _ ((|A.det| : ℝ) : ℂ)⁻¹, tsum_mul_left]

/-- Top coordinates of the representative obtained by setting all prefix
integer coefficients to zero. -/
def projectedShift (K : Matrix (Fin n) (Fin m) ℝ) (c : V n) (z : Z m) : V n :=
  K *ᵥ (fun i => (z i : ℝ)) + c

theorem block_latticePoint (A : Mat n) (B : Mat m) (K : Matrix (Fin n) (Fin m) ℝ)
    (c : V n) (b : V m) (z : Z m) (w : Z n) :
    latticePoint (fromBlocks A K 0 B) (Sum.elim c b) (Sum.elim w z) =
      Sum.elim (point A w + projectedShift K c z) (point B z + b) := by
  rw [latticePoint, fromBlocks_mulVec, zero_mulVec, zero_add]
  funext i
  cases i with
  | inl i =>
    simp only [point, projectedShift, Pi.add_apply, Sum.elim_inl, add_assoc]
    rfl
  | inr i => rfl

private theorem before_block (A : Mat n) (B : Mat m) (K : Matrix (Fin n) (Fin m) ℝ)
    (c : V n) (b : V m) (ξ : V n) (η : V m) (z : Z m) (w : Z n) :
    thetaTerm (Sum.elim ξ η) (latticePoint (fromBlocks A K 0 B)
      (Sum.elim c b) (Sum.elim w z)) = before A B (projectedShift K c) b ξ η (z, w) := by
  rw [block_latticePoint]
  unfold thetaTerm before primalTerm wave weight
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [mul_add, exp_add, Complex.ofReal_mul, e_add]
  ring

/-- Partial Poisson formula for the actual translated lattice. The basis
`[A K; 0 B]` uses orthonormal coordinates adapted to the chosen prefix.
The prefix and suffix matrices may be any nonsingular real matrices.
Zero-dimensional blocks are allowed. -/
theorem partial_theta {A : Mat n} {B : Mat m} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (K : Matrix (Fin n) (Fin m) ℝ) (c : V n) (b : V m) (ξ : V n) (η : V m) :
    Summable (fun w : Set.range (latticePoint (fromBlocks A K 0 B) (Sum.elim c b)) =>
      ‖thetaTerm (Sum.elim ξ η) w.val‖) ∧
    Summable (fun p => ‖after A B (projectedShift K c) b ξ η p‖) ∧
    theta (fromBlocks A K 0 B) (Sum.elim c b) (Sum.elim ξ η) =
      ((|A.det| : ℝ) : ℂ)⁻¹ * ∑' z, ∑' w, after A B (projectedShift K c) b ξ η (z, w) := by
  obtain ⟨hl, hr, h⟩ := partial_poisson ha hb (projectedShift K c) b ξ η
  let E := (Equiv.prodComm (Z m) (Z n)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℤ).symm
  let f := fun z => thetaTerm (Sum.elim ξ η)
    (latticePoint (fromBlocks A K 0 B) (Sum.elim c b) z)
  have hf (p : Z m × Z n) : f (E p) = before A B (projectedShift K c) b ξ η p :=
    before_block A B K c b ξ η p.1 p.2
  have hs : Summable (fun z => ‖f z‖) := by
    apply E.summable_iff.mp
    unfold Function.comp
    simp_rw [hf]
    exact hl
  have hd : (fromBlocks A K 0 B).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero ha hb
  obtain ⟨ht, he⟩ := theta_reindex hd (Sum.elim c b) (Sum.elim ξ η) hs
  exact ⟨ht, hr, he.symm.trans ((E.tsum_eq f).symm.trans ((tsum_congr hf).trans h))⟩

end Partial

section Cosets

variable {m : ℕ}

/-- An affine lattice point belongs to precisely one suffix coset. -/
theorem coset_partition (A : Mat n) {B : Mat m} (hb : B.det ≠ 0)
    (K : Matrix (Fin n) (Fin m) ℝ) (c : V n) (b : V m) (x : V n) (y : V m) :
    Sum.elim x y ∈ Set.range (latticePoint (fromBlocks A K 0 B) (Sum.elim c b)) ↔
      ∃! z : Z m, y = point B z + b ∧ x - projectedShift K c z ∈ Set.range (point A) := by
  constructor
  · rintro ⟨v, hv⟩
    let w := v ∘ Sum.inl
    let z := v ∘ Sum.inr
    have h : Sum.elim (point A w + projectedShift K c z) (point B z + b) = Sum.elim x y := by
      rw [← block_latticePoint]
      exact (congrArg _ (Sum.elim_comp_inl_inr v)).trans hv
    have hx : point A w + projectedShift K c z = x := funext fun i => congrFun h (.inl i)
    have hy : point B z + b = y := funext fun i => congrFun h (.inr i)
    refine ⟨z, ⟨hy.symm, w, eq_sub_iff_add_eq.mpr hx⟩, ?_⟩
    intro t ht
    exact latticePoint_injective hb b (ht.1.symm.trans hy.symm)
  · rintro ⟨z, ⟨hy, w, hw⟩, _⟩
    refine ⟨Sum.elim w z, ?_⟩
    rw [block_latticePoint, eq_sub_iff_add_eq.mp hw, hy]

/-- Intersecting the unshifted lattice with the prefix subspace gives
exactly the lattice generated by the prefix columns. -/
theorem prefix_intersection (A : Mat n) {B : Mat m} (hb : B.det ≠ 0)
    (K : Matrix (Fin n) (Fin m) ℝ) (x : V n) :
    Sum.elim x (0 : V m) ∈ Set.range (latticePoint (fromBlocks A K 0 B) 0) ↔
      x ∈ Set.range (point A) := by
  have hz : (0 : Fin n ⊕ Fin m → ℝ) = Sum.elim (0 : V n) (0 : V m) := by
    funext i
    cases i <;> rfl
  rw [hz, coset_partition A hb]
  have hy : point B 0 + 0 = 0 := by simp [point]; exact mulVec_zero B
  have hc : projectedShift K 0 0 = 0 := by simp [projectedShift]; exact mulVec_zero K
  constructor
  · rintro ⟨z, ⟨h, hx⟩, _⟩
    have he : z = 0 := latticePoint_injective hb 0 (h.symm.trans hy.symm)
    simpa only [he, hc, sub_zero] using hx
  · intro hx
    refine ⟨0, ⟨hy.symm, by simpa only [hc, sub_zero] using hx⟩, ?_⟩
    intro z h
    exact latticePoint_injective hb 0 (h.1.symm.trans hy.symm)

/-- The dual lattice defined intrinsically by integral pairings. -/
def dualSet (A : Mat n) : Set (V n) :=
  {u | ∀ y ∈ Set.range (point A), ∃ k : ℤ, u ⬝ᵥ y = (k : ℝ)}

theorem dual_range {A : Mat n} (ha : A.det ≠ 0) : Set.range (dual A) = dualSet A := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩ y ⟨z, rfl⟩
    exact ⟨_, pairing ha w z⟩
  · intro hu
    have hi (i : Fin n) : ∃ k : ℤ, (Aᵀ *ᵥ u) i = (k : ℝ) := by
      obtain ⟨k, hk⟩ := hu _ ⟨Pi.single i 1, rfl⟩
      have he : (fun j => ((Pi.single i 1 : Z n) j : ℝ)) = (Pi.single i 1 : V n) := by
        funext j
        simp [Pi.single_apply]
      rw [point, he, dotProduct_mulVec, dotProduct_single_one, ← mulVec_transpose] at hk
      exact ⟨k, hk⟩
    choose w hw using hi
    refine ⟨w, ?_⟩
    have ht : Aᵀ.det ≠ 0 := by rw [det_transpose]; exact ha
    apply mulVec_injective_of_det_ne_zero ht
    rw [dual_spec ha]
    exact (funext hw).symm

theorem dual_injective {A : Mat n} (ha : A.det ≠ 0) : Function.Injective (dual A) := by
  intro z w h
  have he := congrArg (Aᵀ *ᵥ ·) h
  rw [dual_spec ha, dual_spec ha] at he
  funext i
  exact_mod_cast congrFun he i

/-- Changing a representative by a prefix lattice vector leaves the
translated dual character unchanged. -/
theorem phase_invariant {A : Mat n} {u : V n} (hu : u ∈ dualSet A) (a : V n)
    {y : V n} (hy : y ∈ Set.range (point A)) : e (u ⬝ᵥ (a + y)) = e (u ⬝ᵥ a) := by
  obtain ⟨k, hk⟩ := hu y hy
  have hi : e (k : ℝ) = 1 := by
    rw [e, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  rw [dotProduct_add, e_add, hk, hi, mul_one]

def representative (B : Mat m) (K : Matrix (Fin n) (Fin m) ℝ) (c : V n) (b : V m)
    (z : Z m) : V n × V m := (projectedShift K c z, point B z + b)

theorem representative_injective {B : Mat m} (hb : B.det ≠ 0)
    (K : Matrix (Fin n) (Fin m) ℝ) (c : V n) (b : V m) :
    Function.Injective (representative B K c b) := by
  intro z w h
  exact latticePoint_injective hb b (congrArg Prod.snd h)

/-- The transformed weight in terms of the two orthogonal components
of the representative and an actual dual lattice point. -/
def cosetTerm (ξ : V n) (η : V m) (t : V n × V m) (u : V n) : ℂ :=
  (exp (-π * (t.2 ⬝ᵥ t.2 + (u - ξ) ⬝ᵥ (u - ξ))) : ℂ) * e (η ⬝ᵥ t.2 + u ⬝ᵥ t.1)

/-- Prefix Poisson summation indexed by genuine coset representatives
and by the full set of vectors pairing integrally with the prefix lattice. -/
theorem partial_sets {A : Mat n} {B : Mat m} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (K : Matrix (Fin n) (Fin m) ℝ) (c : V n) (b : V m) (ξ : V n) (η : V m) :
    Summable (fun x : Set.range (latticePoint (fromBlocks A K 0 B) (Sum.elim c b)) =>
      ‖thetaTerm (Sum.elim ξ η) x.val‖) ∧
    Summable (fun p : Set.range (representative B K c b) × dualSet A =>
      ‖cosetTerm ξ η p.1.val p.2.val‖) ∧
    theta (fromBlocks A K 0 B) (Sum.elim c b) (Sum.elim ξ η) =
      ((|A.det| : ℝ) : ℂ)⁻¹ * ∑' t : Set.range (representative B K c b),
        ∑' u : dualSet A, cosetTerm ξ η t.val u.val := by
  rw [← dual_range ha]
  let E := Equiv.ofInjective _ (representative_injective hb K c b)
  let D := Equiv.ofInjective _ (dual_injective ha)
  obtain ⟨hl, hr, he⟩ := partial_theta ha hb K c b ξ η
  refine ⟨hl, (E.prodCongr D).summable_iff.mp hr, he.trans ?_⟩
  rw [← E.tsum_eq]
  refine congrArg _ (tsum_congr fun z => ?_)
  exact D.tsum_eq (fun u => cosetTerm ξ η (E z).val u.val)

end Cosets

section Ordered

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reordering all coordinates preserves the theta sum. -/
theorem theta_equiv {F : Matrix ι ι ℝ} (hf : F.det ≠ 0) (e : κ ≃ ι)
    (c ξ : ι → ℝ) (hs : Summable (fun z => ‖thetaTerm ξ (latticePoint F c z)‖)) :
    theta (F.submatrix e e) (c ∘ e) (ξ ∘ e) = theta F c ξ := by
  let E := Equiv.arrowCongr e (Equiv.refl ℤ)
  have hd : (F.submatrix e e).det ≠ 0 := by rw [det_submatrix_equiv_self]; exact hf
  have he (x y : ι → ℝ) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y :=
    e.sum_comp (fun i => x i * y i)
  have ht (z : κ → ℤ) :
      thetaTerm (ξ ∘ e) (latticePoint (F.submatrix e e) (c ∘ e) z) =
        thetaTerm ξ (latticePoint F c (E z)) := by
    have hz : latticePoint (F.submatrix e e) (c ∘ e) z = latticePoint F c (E z) ∘ e := by
      rw [latticePoint, submatrix_mulVec_equiv]
      rfl
    rw [hz, thetaTerm, thetaTerm, he, he]
  have hs' : Summable (fun z => ‖thetaTerm (ξ ∘ e) (latticePoint (F.submatrix e e) (c ∘ e) z)‖) := by
    simp_rw [ht]
    exact E.summable_iff.mpr hs
  rw [← (theta_reindex hd _ _ hs').2, ← (theta_reindex hf _ _ hs).2, tsum_congr ht]
  exact E.tsum_eq (fun z => thetaTerm ξ (latticePoint F c z))

theorem theta_rotate {F U : Mat n} (hf : F.det ≠ 0) (hu : Uᵀ * U = 1)
    (c ξ : V n) : theta (U * F) (U *ᵥ c) (U *ᵥ ξ) = theta F c ξ := by
  have hd : (U * F).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero ?_ hf
    intro h
    have := abs_det_orthogonal hu
    simp [h] at this
  have he (z : Z n) : thetaTerm (U *ᵥ ξ) (latticePoint (U * F) (U *ᵥ c) z) =
      thetaTerm ξ (latticePoint F c z) := by
    have hz : latticePoint (U * F) (U *ᵥ c) z = U *ᵥ latticePoint F c z := by
      rw [latticePoint, latticePoint, mulVec_add, mulVec_mulVec]
    rw [hz, thetaTerm, thetaTerm, rotate_dot hu, rotate_dot hu]
  have hs : Summable (fun z => ‖thetaTerm ξ (latticePoint F c z)‖) := (poisson_lattice hf c ξ).1
  have hs' : Summable (fun z => ‖thetaTerm (U *ᵥ ξ) (latticePoint (U * F) (U *ᵥ c) z)‖) := by
    simp_rw [he]
    exact hs
  rw [← (theta_reindex hd _ _ hs').2, ← (theta_reindex hf _ _ hs).2, tsum_congr he]

variable {m : ℕ}

/-- Prefix, suffix and cross blocks in ordered orthonormal coordinates. -/
def front (n m : ℕ) (R : Mat (n + m)) : Mat n :=
  R.submatrix (Fin.castAdd m) (Fin.castAdd m)

def back (n m : ℕ) (R : Mat (n + m)) : Mat m :=
  R.submatrix (Fin.natAdd n) (Fin.natAdd n)

def cross (n m : ℕ) (R : Mat (n + m)) : Matrix (Fin n) (Fin m) ℝ :=
  R.submatrix (Fin.castAdd m) (Fin.natAdd n)

def first (n m : ℕ) (x : V (n + m)) : V n := x ∘ Fin.castAdd m
def last (n m : ℕ) (x : V (n + m)) : V m := x ∘ Fin.natAdd n

theorem Positive.front_pos {R : Mat (n + m)} (h : Positive R) :
    Positive (front n m R) := by
  refine ⟨?_, fun i => h.diag _⟩
  intro i j hij
  exact h.upper (show Fin.castAdd m j < Fin.castAdd m i from hij)

theorem Positive.back_pos {R : Mat (n + m)} (h : Positive R) :
    Positive (back n m R) := by
  refine ⟨?_, fun i => h.diag _⟩
  intro i j hij
  exact h.upper ((Fin.natAdd_lt_natAdd_iff n).mpr hij)

private theorem split_matrix {R : Mat (n + m)} (h : Positive R) :
    R.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (front n m R) (cross n m R) 0 (back n m R) := by
  ext i j
  cases i <;> cases j
  · rfl
  · rfl
  · rename_i i j
    change R (Fin.natAdd n i) (Fin.castAdd m j) = 0
    apply h.upper
    change j.val < n + i.val
    omega
  · rfl

private theorem split_vector (x : V (n + m)) :
    x ∘ finSumFinEquiv = Sum.elim (first n m x) (last n m x) := by
  funext i
  cases i <;> rfl

/-- The transformed summand for the split after `n` columns. -/
def orderedTerm (n m : ℕ) (R : Mat (n + m)) (c ξ : V (n + m)) :=
  after (front n m R) (back n m R) (projectedShift (cross n m R) (first n m c))
    (last n m c) (first n m ξ) (last n m ξ)

/-- Prefix transformation in the ordered orthonormal frame. -/
theorem partial_triangular {R : Mat (n + m)} (h : Positive R) (c ξ : V (n + m)) :
    Summable (fun p => ‖orderedTerm n m R c ξ p‖) ∧
    theta R c ξ = ((front n m R).det : ℂ)⁻¹ *
      ∑' z, ∑' w, orderedTerm n m R c ξ (z, w) := by
  have hs : Summable (fun z => ‖thetaTerm ξ (latticePoint R c z)‖) :=
    (summable_primalTerm h c ξ).norm
  have he := theta_equiv h.det_pos.ne' (finSumFinEquiv (m := n) (n := m)) c ξ hs
  rw [split_matrix h, split_vector, split_vector] at he
  have ha := h.front_pos.det_pos
  obtain ⟨_, hr, ht⟩ := partial_theta ha.ne' h.back_pos.det_pos.ne' (cross n m R)
    (first n m c) (last n m c) (first n m ξ) (last n m ξ)
  rw [abs_of_pos ha] at ht
  exact ⟨hr, he.symm.trans ht⟩

/-- Partial Poisson summation for any ordered real basis and any split
`n + m`. The same orthogonal matrix works for all translations and
modulations. The determinant is the positive prefix covolume. -/
theorem partial_ordered (n m : ℕ) {F : Mat (n + m)} (hf : F.det ≠ 0) :
    ∃ U : Mat (n + m), Uᵀ * U = 1 ∧ Positive (U * F) ∧
      ∀ c ξ : V (n + m),
      Summable (fun x : Set.range (latticePoint F c) => ‖thetaTerm ξ x.val‖) ∧
      Summable (fun p => ‖orderedTerm n m (U * F) (U *ᵥ c) (U *ᵥ ξ) p‖) ∧
      theta F c ξ = ((front n m (U * F)).det : ℂ)⁻¹ *
        ∑' z, ∑' w, orderedTerm n m (U * F) (U *ᵥ c) (U *ᵥ ξ) (z, w) := by
  obtain ⟨U, hu, hr⟩ := triangularize hf
  refine ⟨U, hu, hr, fun c ξ => ?_⟩
  have hs : Summable (fun z => ‖thetaTerm ξ (latticePoint F c z)‖) := (poisson_lattice hf c ξ).1
  obtain ⟨h1, h2⟩ := partial_triangular hr (U *ᵥ c) (U *ᵥ ξ)
  exact ⟨(theta_reindex hf _ _ hs).1, h1, (theta_rotate hf hu c ξ).symm.trans h2⟩

/-- The Gram matrix of the first `n` columns in the original frame. -/
def prefixGram (n m : ℕ) (F : Mat (n + m)) : Mat n :=
  front n m (Fᵀ * F)

theorem gram_front {U F : Mat (n + m)} (hu : Uᵀ * U = 1) (hr : Positive (U * F)) :
    prefixGram n m F = (front n m (U * F))ᵀ * front n m (U * F) := by
  have he : (U * F)ᵀ * (U * F) = Fᵀ * F := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul]
  have hz (i : Fin m) (j : Fin n) : (U * F) (Fin.natAdd n i) (Fin.castAdd m j) = 0 := by
    apply hr.upper
    change j.val < n + i.val
    omega
  rw [prefixGram, ← he]
  ext i j
  change ((U * F)ᵀ * (U * F)) (Fin.castAdd m i) (Fin.castAdd m j) = _
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [transpose_apply, hz, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- The volume factor in the orthogonal frame equals the square root
of the prefix Gram determinant in the original frame. -/
theorem front_covolume {U F : Mat (n + m)} (hu : Uᵀ * U = 1) (hr : Positive (U * F)) :
    (front n m (U * F)).det = √(prefixGram n m F).det := by
  rw [gram_front hu hr, det_mul, det_transpose, ← sq, Real.sqrt_sq hr.front_pos.det_pos.le]


/-- Prefix Poisson formula with the original-frame Gram determinant,
actual suffix representatives and the integral-pairing dual lattice.
The orthogonal change of coordinates depends only on the ordered basis. -/
theorem partial_ordered_sets (n m : ℕ) {F : Mat (n + m)} (hf : F.det ≠ 0) :
    ∃ U : Mat (n + m), Uᵀ * U = 1 ∧ Positive (U * F) ∧
      ∀ c ξ : V (n + m),
      let R := U * F
      let T := Set.range (representative (back n m R) (cross n m R)
        (first n m (U *ᵥ c)) (last n m (U *ᵥ c)))
      let D := dualSet (front n m R)
      let f := cosetTerm (first n m (U *ᵥ ξ)) (last n m (U *ᵥ ξ))
      Summable (fun x : Set.range (latticePoint F c) => ‖thetaTerm ξ x.val‖) ∧
      Summable (fun p : T × D => ‖f p.1.val p.2.val‖) ∧
      theta F c ξ = ((√(prefixGram n m F).det : ℝ) : ℂ)⁻¹ *
        ∑' t : T, ∑' u : D, f t.val u.val := by
  obtain ⟨U, hu, hr⟩ := triangularize hf
  refine ⟨U, hu, hr, fun c ξ => ?_⟩
  have hs : Summable (fun z => ‖thetaTerm ξ (latticePoint F c z)‖) := (poisson_lattice hf c ξ).1
  have hs' : Summable (fun z => ‖thetaTerm (U *ᵥ ξ) (latticePoint (U * F) (U *ᵥ c) z)‖) :=
    (summable_primalTerm hr _ _).norm
  have he := theta_equiv hr.det_pos.ne' (finSumFinEquiv (m := n) (n := m))
    (U *ᵥ c) (U *ᵥ ξ) hs'
  rw [split_matrix hr, split_vector, split_vector, theta_rotate hf hu] at he
  have ha := hr.front_pos.det_pos
  obtain ⟨_, hsum, ht⟩ := partial_sets ha.ne' hr.back_pos.det_pos.ne' (cross n m (U * F))
    (first n m (U *ᵥ c)) (last n m (U *ᵥ c)) (first n m (U *ᵥ ξ)) (last n m (U *ᵥ ξ))
  rw [abs_of_pos ha, front_covolume hu hr] at ht
  exact ⟨(theta_reindex hf _ _ hs).1, hsum, he.symm.trans ht⟩

end Ordered

end DLog.Triangular
