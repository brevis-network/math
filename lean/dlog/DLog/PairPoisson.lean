import DLog.Triangular

/-!
# Poisson summation for a positive definite quadratic form

A real square root is used to prove the transform. The transformed
integer sum also has a rectangular lattice realization for any factor
of the inverse form, including a rational factor with more rows than
columns. The integer dimension is unchanged.
-/

noncomputable section

namespace DLog.PairPoisson

open Matrix Real
open Triangular (Mat V Z)
open Poisson (e frequency thetaTerm)

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {d k m : ℕ}

def realVec (y : Z d) : V d := fun i => (y i : ℝ)

def form (G : Mat d) (v : V d) : ℝ := v ⬝ᵥ G *ᵥ v

/-- Gaussian with center β and character evaluated at the integer point. -/
def primal (G : Mat d) (β ν : V d) (y : Z d) : ℂ :=
  (exp (-π * form G (realVec y - β)) : ℂ) * e (ν ⬝ᵥ realVec y)

/-- On the Fourier side the phase uses the displaced point. -/
def dual (G : Mat d) (β ν : V d) (l : Z d) : ℂ :=
  (exp (-π * form G⁻¹ (realVec l - ν)) : ℂ) * e (-(β ⬝ᵥ (realVec l - ν)))

private theorem gram_dot (R : Rect m d) (x y : V d) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ (Rᵀ * R) *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, transpose_transpose]

open scoped MatrixOrder in
/-- A square Gram factor exists also in dimension zero. -/
theorem factor_exists {G : Mat d} (hG : G.PosDef) :
    ∃ U : Mat d, Uᵀ * U = G ∧ U.det ≠ 0 := by
  let U := CFC.sqrt G
  have hs : Uᵀ = U := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg G).posSemidef.isHermitian.eq
  have he : Uᵀ * U = G := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  refine ⟨U, he, ?_⟩
  have h := hG.det_pos.ne'
  rw [← he, det_mul] at h
  exact (mul_ne_zero_iff.mp h).2

theorem inverse_factor {G U : Mat d} (h : Uᵀ * U = G) :
    ((Uᵀ)⁻¹)ᵀ * (Uᵀ)⁻¹ = G⁻¹ := by
  rw [← h, transpose_nonsing_inv, transpose_transpose, Matrix.mul_inv_rev]

private theorem dual_dot {U : Mat d} (hu : U.det ≠ 0) (a v : V d) :
    ((Uᵀ)⁻¹ *ᵥ a) ⬝ᵥ (U *ᵥ v) = a ⬝ᵥ v := by
  have h : IsUnit (Uᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hu
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

private theorem primal_eq {G U : Mat d} (h : Uᵀ * U = G) (hu : U.det ≠ 0)
    (β ν : V d) (y : Z d) :
    primal G β ν y = e (ν ⬝ᵥ β) *
      Triangular.primalTerm U (-(U *ᵥ β)) ((Uᵀ)⁻¹ *ᵥ ν) y := by
  have hx : Triangular.point U y + -(U *ᵥ β) = U *ᵥ (realVec y - β) := by
    rw [mulVec_sub, sub_eq_add_neg]
    rfl
  rw [primal, Triangular.primalTerm, Triangular.wave, Triangular.weight, hx, dual_dot hu,
    gram_dot, h, mul_left_comm (e _), ← Poisson.e_add, dotProduct_sub, add_sub_cancel]
  rfl

private theorem dual_eq {G U : Mat d} (h : Uᵀ * U = G) (hu : U.det ≠ 0)
    (β ν : V d) (l : Z d) :
    dual G β ν l = e (ν ⬝ᵥ β) *
      Triangular.dualTerm U (-(U *ᵥ β)) ((Uᵀ)⁻¹ *ᵥ ν) l := by
  have hx : Triangular.dual U l = (Uᵀ)⁻¹ *ᵥ realVec l := rfl
  rw [dual, Triangular.dualTerm, Triangular.wave, Triangular.weight, hx, ← mulVec_sub,
    dotProduct_neg, dual_dot hu, gram_dot, inverse_factor h, mul_left_comm (e _),
    ← Poisson.e_add]
  have hp : -(β ⬝ᵥ (realVec l - ν)) = ν ⬝ᵥ β + -(realVec l ⬝ᵥ β) := by
    rw [dotProduct_comm β, sub_dotProduct]
    ring
  rw [hp]
  rfl

/-- Poisson summation for an arbitrary real symmetric positive definite
form, translation and modulation. Both sums are absolutely convergent. -/
theorem poisson {G : Mat d} (hG : G.PosDef) (β ν : V d) :
    Summable (fun y => ‖primal G β ν y‖) ∧
    Summable (fun l => ‖dual G β ν l‖) ∧
    (∑' y, primal G β ν y) = (√G.det : ℂ)⁻¹ * ∑' l, dual G β ν l := by
  obtain ⟨U, h, hu⟩ := factor_exists hG
  obtain ⟨hs, ht, he⟩ := Triangular.poisson_lattice hu (-(U *ᵥ β)) ((Uᵀ)⁻¹ *ᵥ ν)
  have hd : √G.det = |U.det| := by
    rw [← h, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  simp only [primal_eq h hu, dual_eq h hu, norm_mul, Poisson.norm_e, one_mul]
  refine ⟨hs, ht, ?_⟩
  rw [tsum_mul_left, tsum_mul_left, he, hd, mul_left_comm]

/-- The outer variables are ordered before the variables for the form. -/
def initial (σ : ℝ) (G : Mat d) (β : V d) (δ : ℝ) (A : Rect k d) (c : V d)
    (p : Z k × Z d) : ℂ :=
  (exp (-π * (σ ^ 2 * (realVec p.1 ⬝ᵥ realVec p.1) + (form G (realVec p.2 - β) + δ))) : ℂ) *
    e (frequency A c p.1 ⬝ᵥ realVec p.2)

def residual (A : Rect k d) (c : V d) (p : Z k × Z d) : V d :=
  realVec p.2 - frequency A c p.1

def transformed (σ : ℝ) (G : Mat d) (β : V d) (A : Rect k d) (c : V d)
    (p : Z k × Z d) : ℂ :=
  (exp (-π * (σ ^ 2 * (realVec p.1 ⬝ᵥ realVec p.1) + form G⁻¹ (residual A c p))) : ℂ) *
    e (-(β ⬝ᵥ residual A c p))

def prefactor (G : Mat d) (δ : ℝ) : ℝ := exp (-π * δ) / √G.det

private def outer (σ : ℝ) (x : Z k) : ℂ :=
  exp (-π * (σ ^ 2 * (realVec x ⬝ᵥ realVec x)))

private theorem initial_product (σ : ℝ) (G : Mat d) (β : V d) (δ : ℝ)
    (A : Rect k d) (c : V d) (p : Z k × Z d) :
    initial σ G β δ A c p = (exp (-π * δ) : ℂ) *
      (outer σ p.1 * primal G β (frequency A c p.1) p.2) := by
  simp only [initial, outer, primal, mul_add, exp_add, Complex.ofReal_mul]
  ring

private theorem transformed_product (σ : ℝ) (G : Mat d) (β : V d)
    (A : Rect k d) (c : V d) (p : Z k × Z d) :
    transformed σ G β A c p = outer σ p.1 * dual G β (frequency A c p.1) p.2 := by
  rw [transformed, outer, dual, residual, mul_add, exp_add, Complex.ofReal_mul, mul_assoc]

private theorem norm_outer (σ : ℝ) (x : Z k) :
    ‖outer σ x‖ = Triangular.weight (Triangular.point (diagonal fun _ => σ) x + 0) := by
  have hx : Triangular.point (diagonal fun _ => σ) x = σ • realVec x := by
    ext i
    exact mulVec_diagonal _ _ _
  rw [outer, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    add_zero, hx, Triangular.weight, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc σ, ← sq]

/-- The outer Gaussian controls both joint sums uniformly in the varying
frequency. Absolute summability permits regrouping by shells on either side. -/
theorem joint {σ : ℝ} (hs : 0 < σ) {G : Mat d} (hG : G.PosDef) (β : V d) (δ : ℝ)
    (A : Rect k d) (c : V d) :
    Summable (fun p => ‖initial σ G β δ A c p‖) ∧
    Summable (fun p => ‖transformed σ G β A c p‖) ∧
    (∑' p, initial σ G β δ A c p) =
      (prefactor G δ : ℂ) * ∑' p, transformed σ G β A c p := by
  obtain ⟨U, h, hu⟩ := factor_exists hG
  have hx : (diagonal (fun _ : Fin k => σ)).det ≠ 0 := by
    rw [det_diagonal]
    exact (Finset.prod_pos (fun _ _ => hs)).ne'
  obtain ⟨_, _, hX, _⟩ := Triangular.mass_lattice hx
  obtain ⟨_, _, hU, hD⟩ := Triangular.mass_lattice hu
  have hl : Summable (fun p => ‖initial σ G β δ A c p‖) := by
    simp only [initial_product, primal_eq h hu, norm_mul, Poisson.norm_e, one_mul,
      norm_outer, Triangular.primalTerm, Triangular.norm_wave]
    exact ((hX 0).fiber (fun _ => hU (-(U *ᵥ β)))).summable.mul_left _
  have hr : Summable (fun p => ‖transformed σ G β A c p‖) := by
    simp only [transformed_product, dual_eq h hu, norm_mul, Poisson.norm_e, one_mul,
      norm_outer, Triangular.dualTerm, Triangular.norm_wave, sub_eq_add_neg]
    exact ((hX 0).fiber (fun x => hD (-((Uᵀ)⁻¹ *ᵥ frequency A c x)))).summable
  refine ⟨hl, hr, ?_⟩
  rw [hl.of_norm.tsum_prod, hr.of_norm.tsum_prod, ← tsum_mul_left]
  apply tsum_congr
  intro x
  simp_rw [initial_product, transformed_product, tsum_mul_left, (poisson hG β (frequency A c x)).2.2]
  rw [prefactor, Complex.ofReal_div]
  ring

section Data

variable {K : Type} [CommRing K]

/-- The factor can have more rows than columns. -/
def basis (σ : K) (A : Matrix (Fin k) (Fin d) K) (R : Matrix (Fin m) (Fin d) K) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin d) K :=
  fromBlocks (σ • 1) 0 (-(R * Aᵀ)) R

def shift (k : ℕ) (R : Matrix (Fin m) (Fin d) K) (c : Fin d → K) :
    Fin k ⊕ Fin m → K :=
  Sum.elim 0 (-(R *ᵥ c))

def modulation (k : ℕ) (R : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K)
    (β : Fin d → K) : Fin k ⊕ Fin m → K :=
  Sum.elim 0 (-(R *ᵥ (G *ᵥ β)))

theorem basis_mulVec (σ : K) (A : Matrix (Fin k) (Fin d) K) (R : Matrix (Fin m) (Fin d) K)
    (u : Fin k → K) (v : Fin d → K) :
    basis σ A R *ᵥ (Sum.elim u v) = Sum.elim (σ • u) (R *ᵥ (v - Aᵀ *ᵥ u)) := by
  rw [basis, fromBlocks_mulVec, smul_mulVec, one_mulVec, zero_mulVec, add_zero,
    neg_mulVec, ← mulVec_mulVec, mulVec_sub, sub_eq_add_neg, add_comm (-(R *ᵥ _))]
  rfl

/-- The shift has explicit coordinates in the column space. -/
theorem shift_eq (σ : K) (A : Matrix (Fin k) (Fin d) K)
    (R : Matrix (Fin m) (Fin d) K) (c : Fin d → K) :
    shift k R c = basis σ A R *ᵥ Sum.elim 0 (-c) := by
  rw [basis_mulVec, smul_zero, mulVec_zero, sub_zero, mulVec_neg, shift]

theorem modulation_eq (σ : K) (A : Matrix (Fin k) (Fin d) K)
    (R : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) (β : Fin d → K) :
    modulation k R G β = basis σ A R *ᵥ Sum.elim 0 (-(G *ᵥ β)) :=
  shift_eq σ A R _

end Data

/-- An explicit left inverse uses only the input form and the given factor. -/
def leftInverse {K : Type} [Field K] (σ : K) (A : Matrix (Fin k) (Fin d) K)
    (R : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin k ⊕ Fin d) (Fin k ⊕ Fin m) K :=
  fromBlocks (σ⁻¹ • 1) 0 (σ⁻¹ • Aᵀ) (G * Rᵀ)

theorem leftInverse_mul {K : Type} [Field K] {σ : K} (hs : σ ≠ 0)
    {G : Matrix (Fin d) (Fin d) K} (hg : G.det ≠ 0)
    {R : Matrix (Fin m) (Fin d) K} (hr : Rᵀ * R = G⁻¹) (A : Matrix (Fin k) (Fin d) K) :
    leftInverse σ A R G * basis σ A R = 1 := by
  have he : G * Rᵀ * R = 1 := by
    rw [Matrix.mul_assoc, hr, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)]
  rw [leftInverse, basis, fromBlocks_multiply]
  simp [Matrix.mul_smul, smul_smul, hs, ← Matrix.mul_assoc, he]

theorem basis_rank {K : Type} [Field K] {σ : K} (hs : σ ≠ 0)
    {G : Matrix (Fin d) (Fin d) K} (hg : G.det ≠ 0)
    {R : Matrix (Fin m) (Fin d) K} (hr : Rᵀ * R = G⁻¹) (A : Matrix (Fin k) (Fin d) K) :
    (basis σ A R).rank = k + d := by
  have hl := rank_mul_le_right (leftInverse σ A R G) (basis σ A R)
  rw [leftInverse_mul hs hg hr, rank_one, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hl
  exact le_antisymm (by simpa using (basis σ A R).rank_le_card_width) hl

theorem basis_injective {K : Type} [Field K] {σ : K} (hs : σ ≠ 0)
    {G : Matrix (Fin d) (Fin d) K} (hg : G.det ≠ 0)
    {R : Matrix (Fin m) (Fin d) K} (hr : Rᵀ * R = G⁻¹) (A : Matrix (Fin k) (Fin d) K) :
    Function.Injective (basis σ A R).mulVec := by
  intro x y h
  have he := congrArg (leftInverse σ A R G).mulVec h
  rwa [mulVec_mulVec, mulVec_mulVec, leftInverse_mul hs hg hr, one_mulVec, one_mulVec] at he

section Rectangular

variable {ι κ : Type} [Fintype κ]

/-- A rectangular version of the integer parametrization of a shifted lattice. -/
def point (F : Matrix ι κ ℝ) (a : ι → ℝ) (z : κ → ℤ) : ι → ℝ :=
  F *ᵥ (fun i => (z i : ℝ)) + a

theorem point_injective {F : Matrix ι κ ℝ} (hf : Function.Injective F.mulVec) (a : ι → ℝ) :
    Function.Injective (point F a) := by
  intro x y h
  have he := hf (add_right_cancel h)
  ext i
  exact_mod_cast congrFun he i

variable [Fintype ι]

/-- Sum over the actual points in the translated lattice, in its ambient space. -/
def theta (F : Matrix ι κ ℝ) (a ξ : ι → ℝ) : ℂ :=
  ∑' w : Set.range (point F a), thetaTerm ξ w.val

theorem theta_reindex {F : Matrix ι κ ℝ} (hf : Function.Injective F.mulVec) (a ξ : ι → ℝ)
    (hs : Summable (fun z => ‖thetaTerm ξ (point F a z)‖)) :
    Summable (fun w : Set.range (point F a) => ‖thetaTerm ξ w.val‖) ∧
    (∑' z, thetaTerm ξ (point F a z)) = theta F a ξ := by
  let E := Equiv.ofInjective _ (point_injective hf a)
  exact ⟨E.summable_iff.mp hs, E.tsum_eq (fun w => thetaTerm ξ w.val)⟩

theorem theta_square (F : Matrix ι ι ℝ) (a ξ : ι → ℝ) :
    theta F a ξ = Poisson.theta F a ξ := rfl

end Rectangular

/-- The lattice vector in the two orthogonal ambient coordinate blocks. -/
theorem block_point (σ : ℝ) (A : Rect k d) (R : Rect m d) (c : V d) (x : Z k) (l : Z d) :
    point (basis σ A R) (shift k R c) (Sum.elim x l) =
      Sum.elim (σ • realVec x) (R *ᵥ residual A c (x, l)) := by
  have he : (fun i => ((Sum.elim x l i : ℤ) : ℝ)) = Sum.elim (realVec x) (realVec l) := by
    funext i
    cases i <;> rfl
  rw [point, he, basis_mulVec, shift]
  have hr : residual A c (x, l) = (realVec l - Aᵀ *ᵥ realVec x) - c := by
    rw [residual, frequency, ← sub_sub]
    rfl
  rw [hr, mulVec_sub R _ c, sub_eq_add_neg]
  funext i
  cases i <;> simp [sub_eq_add_neg]

private theorem sum_dot {x u : V k} {y v : V m} :
    Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem block_energy {G : Mat d} {R : Rect m d} (hR : Rᵀ * R = G⁻¹)
    (σ : ℝ) (A : Rect k d) (c : V d) (x : Z k) (l : Z d) :
    let w := point (basis σ A R) (shift k R c) (Sum.elim x l)
    w ⬝ᵥ w = σ ^ 2 * (realVec x ⬝ᵥ realVec x) + form G⁻¹ (residual A c (x, l)) := by
  dsimp only
  rw [block_point, sum_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc σ, ← sq, gram_dot, hR, form]

theorem block_phase {G : Mat d} (hG : G.PosDef) {R : Rect m d} (hR : Rᵀ * R = G⁻¹)
    (σ : ℝ) (β : V d) (A : Rect k d) (c : V d) (x : Z k) (l : Z d) :
    modulation k R G β ⬝ᵥ point (basis σ A R) (shift k R c) (Sum.elim x l) =
      -(β ⬝ᵥ residual A c (x, l)) := by
  have he : Gᵀ = G := isHermitian_iff_isSymm.mp hG.isHermitian
  rw [modulation, block_point, sum_dot, zero_dotProduct, zero_add, neg_dotProduct,
    gram_dot, hR, dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, he,
    mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), one_mulVec]

/-- The phase and the energy agree pointwise, for every rectangular inverse factor. -/
theorem block_thetaTerm {G : Mat d} (hG : G.PosDef) {R : Rect m d} (hR : Rᵀ * R = G⁻¹)
    (σ : ℝ) (β : V d) (A : Rect k d) (c : V d) (x : Z k) (l : Z d) :
    thetaTerm (modulation k R G β) (point (basis σ A R) (shift k R c) (Sum.elim x l)) =
      transformed σ G β A c (x, l) := by
  rw [thetaTerm, block_energy hR, block_phase hG hR]
  rfl

/-- Each real ball node is exactly one shifted lattice theta value times
the scalar from completing the square and applying Poisson summation. -/
theorem joint_theta {σ : ℝ} (hs : 0 < σ) {G : Mat d} (hG : G.PosDef)
    {R : Rect m d} (hR : Rᵀ * R = G⁻¹) (β : V d) (δ : ℝ) (A : Rect k d) (c : V d) :
    Summable (fun p => ‖initial σ G β δ A c p‖) ∧
    Summable (fun w : Set.range (point (basis σ A R) (shift k R c)) =>
      ‖thetaTerm (modulation k R G β) w.val‖) ∧
    (∑' p, initial σ G β δ A c p) =
      (prefactor G δ : ℂ) * theta (basis σ A R) (shift k R c) (modulation k R G β) := by
  obtain ⟨hl, hr, he⟩ := joint hs hG β δ A c
  let E := (Equiv.sumArrowEquivProdArrow (Fin k) (Fin d) ℤ).symm
  let f := fun z => thetaTerm (modulation k R G β) (point (basis σ A R) (shift k R c) z)
  have hf (p : Z k × Z d) : f (E p) = transformed σ G β A c p :=
    block_thetaTerm hG hR σ β A c p.1 p.2
  have hz : Summable (fun z => ‖f z‖) := by
    apply E.summable_iff.mp
    unfold Function.comp
    simp_rw [hf]
    exact hr
  obtain ⟨ht, hsum⟩ := theta_reindex (basis_injective hs.ne' hG.det_pos.ne' hR A)
    (shift k R c) (modulation k R G β) hz
  refine ⟨hl, ht, ?_⟩
  rw [he, ← hsum, ← E.tsum_eq f, tsum_congr hf]

/-- A square realization always exists over the reals. -/
theorem joint_square {σ : ℝ} (hs : 0 < σ) {G : Mat d} (hG : G.PosDef) :
    ∃ R : Mat d, Rᵀ * R = G⁻¹ ∧ R.det ≠ 0 ∧ ∀ (β : V d) (δ : ℝ) (A : Rect k d) (c : V d),
    (∑' p, initial σ G β δ A c p) =
      (prefactor G δ : ℂ) * Poisson.theta (basis σ A R) (shift k R c) (modulation k R G β) := by
  obtain ⟨R, hr, hd⟩ := factor_exists hG.inv
  exact ⟨R, hr, hd, fun β δ A c => (joint_theta hs hG hr β δ A c).2.2⟩

end DLog.PairPoisson
