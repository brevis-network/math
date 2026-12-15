import Mathlib

/-!
# Cube moments of a quadratic polynomial

The cube integral is a linear functional on multivariate polynomials over
a field of characteristic zero. We integrate monomials exactly. Fixing one
coordinate gives a polynomial on the smaller set of free coordinates.

When the linear coefficient belongs to the image of the symmetric matrix,
the proof uses the divergence of a translated radial field. Otherwise it
uses a constant vector in the kernel. All pairings are bilinear, including
for complex coefficients.

* `cube_integral` and `face_integral` identify the symbolic functionals with
  their Lebesgue integrals under any coefficient homomorphism into ℂ.
* `image_recurrence` and `kernel_recurrence` hold at every order, including zero.
* `reduce_integral` gives a bounded recursive specification of the integral.
* `taylor_denominator` clears the denominator of the final sum of moments.
* `indexed_recurrence` gives explicit square transitions on labelled faces.
  Together with `indexed_vertex` and `indexed_root_sum`, this is the input
  to the separate path-summation and modular arithmetic arguments.

The recursion is a value specification with abstract witness choices.
The size of the linear systems and the cost of solving them are separate
from the identities below.
-/

noncomputable section

namespace FaceMoments

open MvPolynomial Finset

variable {ι K : Type*} [Field K] [Fintype ι]

/-- The integral of a polynomial over the unit cube, by linearity on monomials. -/
def cube : MvPolynomial ι K →ₗ[K] K :=
  (basisMonomials ι K).constr K (fun d => ∏ i, ((d i : K) + 1)⁻¹)

theorem cube_monomial (d : ι →₀ ℕ) (a : K) :
    cube (monomial d a) = a * ∏ i, ((d i : K) + 1)⁻¹ := by
  have h : monomial d a = a • (basisMonomials ι K) d := by
    rw [coe_basisMonomials, smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [h, map_smul, cube, Module.Basis.constr_basis, smul_eq_mul]

theorem cube_C_mul (a : K) (p : MvPolynomial ι K) :
    cube (C a * p) = a * cube p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

section Faces

variable [DecidableEq ι]

/-- Variables left free after fixing coordinate `i`. -/
abbrev Free (i : ι) := {j : ι // j ≠ i}

/-- Substitute `t` for the indicated coordinate, retaining the other variables. -/
def fixCoord (i : ι) (t : K) : MvPolynomial ι K →ₐ[K] MvPolynomial (Free i) K :=
  bind₁ fun j => if h : j ≠ i then X (⟨j, h⟩ : Free i) else C t

omit [Fintype ι] in
theorem fixCoord_self (i : ι) (t : K) : fixCoord i t (X i) = C t := by
  simp [fixCoord]

omit [Fintype ι] in
theorem fixCoord_free (i : ι) (t : K) (j : Free i) :
    fixCoord i t (X j.val) = X j := by
  simp [fixCoord, j.property]

omit [Fintype ι] in
theorem fixCoord_C (i : ι) (t a : K) : fixCoord i t (C a) = C a := by
  simp [fixCoord]

/-- Integral on the indicated coordinate face, of dimension one less. -/
def face (i : ι) (t : K) : MvPolynomial ι K →ₗ[K] K :=
  cube.comp (fixCoord i t).toLinearMap

theorem face_apply (i : ι) (t : K) (p : MvPolynomial ι K) :
    face i t p = cube (fixCoord i t p) := rfl

theorem face_X_mul (i : ι) (t : K) (p : MvPolynomial ι K) :
    face i t (X i * p) = t * face i t p := by
  rw [face_apply, map_mul, fixCoord_self, cube_C_mul, face_apply]

theorem face_C_mul (i : ι) (t a : K) (p : MvPolynomial ι K) :
    face i t (C a * p) = a * face i t p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem face_monomial (i : ι) (t : K) (d : ι →₀ ℕ) (a : K) :
    face i t (monomial d a) =
      a * t ^ d i * ∏ j ∈ univ.erase i, ((d j : K) + 1)⁻¹ := by
  let e : Free i →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Free i => d j.val)
  have he (j : Free i) : e j = d j.val := by simp [e]
  have hsub (j : ι) : j ∈ univ.erase i ↔ j ≠ i := by simp
  have hfix : fixCoord i t (monomial d a) = monomial e (a * t ^ d i) := by
    rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), map_mul, fixCoord_C, map_prod,
      ← mul_prod_erase _ _ (mem_univ i), map_pow, fixCoord_self,
      prod_subtype (F := inferInstanceAs (Fintype (Free i))) _ hsub, map_mul, map_pow, mul_assoc]
    congr 2
    exact prod_congr rfl (fun j _ => by rw [map_pow, fixCoord_free i t j, he j])
  rw [face_apply, hfix, cube_monomial, prod_subtype (F := inferInstanceAs (Fintype (Free i))) _ hsub]
  simp only [he]

variable [CharZero K]

/-- The fundamental theorem in one coordinate, proved on monomials. -/
theorem cube_pderiv (i : ι) (p : MvPolynomial ι K) :
    cube (pderiv i p) = face i 1 p - face i 0 p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
    ring
  | monomial d a =>
    rw [pderiv_monomial, cube_monomial, face_monomial, face_monomial]
    by_cases hd : d i = 0
    · simp [hd]
    have hprod :
        (∏ j ∈ univ.erase i, (((d - Finsupp.single i 1 : ι →₀ ℕ) j : K) + 1)⁻¹) =
          ∏ j ∈ univ.erase i, ((d j : K) + 1)⁻¹ := by
      refine prod_congr rfl fun j hj => ?_
      simp [(mem_erase.mp hj).1.symm]
    rw [← mul_prod_erase _ _ (mem_univ i), hprod, Finsupp.tsub_apply, Finsupp.single_eq_same,
      ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd),
      one_pow, zero_pow hd, mul_one, mul_zero, zero_mul, sub_zero]
    have hn : (d i : K) ≠ 0 := by exact_mod_cast hd
    field_simp

end Faces

section Analytic

open MeasureTheory

private theorem integral_power (n : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) 1, (t : ℂ) ^ n) = ((n : ℂ) + 1)⁻¹ := by
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-- For complex coefficients, or coefficients mapped to the complex numbers,
the symbolic integral is the usual Lebesgue integral on the real unit cube. -/
theorem cube_integral (φ : K →+* ℂ) (p : MvPolynomial ι K) :
    φ (cube p) = ∫ x in Set.Icc (0 : ι → ℝ) 1,
      eval (fun i => (x i : ℂ)) (MvPolynomial.map φ p) := by
  have hi (f : MvPolynomial ι ℂ) :
      IntegrableOn (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) f) (Set.Icc 0 1) :=
    (f.continuous_eval.comp (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (continuous_apply i))).integrableOn_Icc
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    rw [integral_add (hi _) (hi _), hp, hq]
  | monomial d a =>
    have hprod (x : ι → ℝ) : d.prod (fun i n => (x i : ℂ) ^ n) = ∏ i, (x i : ℂ) ^ d i :=
      Finsupp.prod_fintype d (fun i n => (x i : ℂ) ^ n) (fun i => pow_zero _)
    simp only [cube_monomial, map_mul, map_prod, map_inv₀, map_add, map_natCast, map_one,
      map_monomial, eval_monomial, hprod]
    rw [integral_const_mul, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun (i : ι) (x : ℝ) => (x : ℂ) ^ d i)]
    simp only [Pi.zero_apply, Pi.one_apply, integral_power]

/-- The lower-dimensional integral substitutes the fixed coordinate directly
in the original polynomial. The other coordinates are integrated freely. -/
theorem face_integral [DecidableEq ι] (φ : K →+* ℂ) (i : ι) (t : K)
    (p : MvPolynomial ι K) :
    φ (face i t p) = ∫ x in Set.Icc (0 : Free i → ℝ) 1,
      eval (fun j => if h : j ≠ i then (x ⟨j, h⟩ : ℂ) else φ t)
        (MvPolynomial.map φ p) := by
  rw [face_apply, cube_integral φ]
  congr 1
  funext x
  rw [fixCoord, map_bind₁, ← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval]
  congr 2
  funext j
  split <;> simp_all

end Analytic

section Quadratic

open scoped Matrix

/-- The bilinear linear term, with no conjugation of coefficients. -/
def lin (u : ι → K) : MvPolynomial ι K := ∑ i, C (u i) * X i

/-- The homogeneous quadratic term. -/
def quad (A : Matrix ι ι K) : MvPolynomial ι K := ∑ i, X i * lin (A i)

/-- A quadratic polynomial in the free variables of the current face. -/
def polynomial (A : Matrix ι ι K) (b : ι → K) (c : K) : MvPolynomial ι K :=
  quad A + lin b + C c

variable {A : Matrix ι ι K} {b z v : ι → K} {c : K}

theorem pderiv_lin (u : ι → K) (i : ι) : pderiv i (lin u) = C (u i) := by
  classical
  simp [lin, pderiv_X, Pi.single_apply]

theorem pderiv_quad (hA : A.IsSymm) (i : ι) :
    pderiv i (quad A) = 2 * lin (A i) := by
  classical
  rw [quad, map_sum]
  simp only [pderiv_mul, pderiv_lin, pderiv_X, Pi.single_apply, ite_mul, one_mul,
    zero_mul, sum_add_distrib, two_mul]
  simp only [sum_ite_eq', mem_univ, if_true]
  congr 1
  unfold lin
  exact sum_congr rfl fun j _ => by rw [hA.apply i j, mul_comm]

theorem gradient (hA : A.IsSymm) (i : ι) :
    pderiv i (polynomial A b c) = 2 * lin (A i) + C (b i) := by
  rw [polynomial, map_add, map_add, pderiv_quad hA, pderiv_lin, pderiv_C, add_zero]

theorem euler (hA : A.IsSymm) (b : ι → K) (c : K) :
    (∑ i, X i * pderiv i (polynomial A b c)) =
      2 * polynomial A b c - lin b - C (2*c) := by
  simp only [gradient hA, mul_add, sum_add_distrib]
  have h₁ : (∑ i, X i * (2 * lin (A i))) = 2 * quad A := by
    rw [quad, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h₂ : (∑ i, X i * C (b i)) = lin b := sum_congr rfl fun i _ => mul_comm _ _
  rw [h₁, h₂, polynomial, map_mul, map_ofNat]
  ring

theorem directional (hA : A.IsSymm) (b u : ι → K) (c : K) :
    (∑ i, C (u i) * pderiv i (polynomial A b c)) =
      lin (fun i => 2 * (A *ᵥ u) i) + C (u ⬝ᵥ b) := by
  simp only [gradient hA, mul_add, sum_add_distrib]
  congr 1
  · simp only [lin, Matrix.mulVec, dotProduct, mul_sum, map_sum, sum_mul, map_mul,
      map_ofNat]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hA.apply j i]
    ring
  · rw [dotProduct, map_sum]
    exact sum_congr rfl fun _ _ => (map_mul _ _ _).symm

theorem translated_euler (hA : A.IsSymm) (hz : ∀ i, 2 * (A *ᵥ z) i = b i) (c : K) :
    (∑ i, (X i + C (z i)) * pderiv i (polynomial A b c)) =
      2 * polynomial A b c - C (2*c - z ⬝ᵥ b) := by
  simp only [add_mul, sum_add_distrib, euler hA, directional hA, hz, map_sub]
  ring

theorem kernel_direction (hA : A.IsSymm) (hv : A *ᵥ v = 0) (hb : v ⬝ᵥ b = 1) (c : K) :
    (∑ i, C (v i) * pderiv i (polynomial A b c)) = 1 := by
  rw [directional hA, hv, hb]
  simp [lin]

end Quadratic

section Restriction

variable [DecidableEq ι]

theorem free_card (i : ι) : Fintype.card (Free i) = Fintype.card ι - 1 := by
  simp [Free]

theorem free_lt (i : ι) : Fintype.card (Free i) < Fintype.card ι :=
  Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)

/-- Removing variable i from a sum and reindexing the remaining terms. -/
private theorem split_sum {M : Type*} [AddCommMonoid M] (i : ι) (f : ι → M) :
    ∑ j, f j = f i + ∑ j : Free i, f j.val := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  congr 1
  exact sum_subtype _ (fun _ => by simp) _

theorem fixCoord_lin (i : ι) (t : K) (b : ι → K) :
    fixCoord i t (lin b) = C (b i * t) + lin (fun j : Free i => b j.val) := by
  rw [lin, map_sum, split_sum i, map_mul, fixCoord_C, fixCoord_self, map_mul, lin]
  congr 1
  exact sum_congr rfl fun j _ => by rw [map_mul, fixCoord_C, fixCoord_free]

/-- Fixing one variable leaves a symmetric principal submatrix. -/
def childMatrix (A : Matrix ι ι K) (i : ι) : Matrix (Free i) (Free i) K :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype ι] [Field K] [DecidableEq ι] in
theorem child_symmetric {A : Matrix ι ι K} (hA : A.IsSymm) (i : ι) :
    (childMatrix A i).IsSymm := hA.submatrix _

/-- The linear coefficient after fixing `xᵢ = t`. -/
def childLinear (A : Matrix ι ι K) (b : ι → K) (i : ι) (t : K) (j : Free i) :=
  b j.val + 2*t*A i j.val

/-- The constant term after fixing `xᵢ = t`. -/
def childConstant (A : Matrix ι ι K) (b : ι → K) (c : K) (i : ι) (t : K) :=
  c + b i*t + A i i*t^2

private theorem fixCoord_quad {A : Matrix ι ι K} (hA : A.IsSymm) (i : ι) (t : K) :
    fixCoord i t (quad A) =
      C (A i i*t^2) + C (2*t) * lin (fun j : Free i => A i j.val) + quad (childMatrix A i) := by
  rw [quad, map_sum, split_sum i, map_mul, fixCoord_self, fixCoord_lin]
  simp_rw [map_mul, fixCoord_free, fixCoord_lin, mul_add]
  rw [sum_add_distrib]
  have hcross : (∑ j : Free i, X j * C (A j.val i * t)) =
      C t * lin (fun j : Free i => A i j.val) := by
    rw [lin, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hA.apply i j.val, map_mul]
    ring
  have hquad : (∑ j : Free i, X j * lin (fun k : Free i => A j.val k.val)) =
      quad (childMatrix A i) := rfl
  rw [hcross, hquad, map_pow, map_ofNat]
  ring

/-- The two recurrences may be used again on every child. This identity
specifies all coefficients of the restricted polynomial. -/
theorem fixCoord_polynomial {A : Matrix ι ι K} (hA : A.IsSymm) (b : ι → K) (c : K)
    (i : ι) (t : K) :
    fixCoord i t (polynomial A b c) = polynomial (childMatrix A i)
      (childLinear A b i t) (childConstant A b c i t) := by
  have hlin : lin (childLinear A b i t) =
      lin (fun j : Free i => b j.val) + C (2*t) * lin (fun j : Free i => A i j.val) := by
    simp only [childLinear, lin, map_add, map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [polynomial, map_add, map_add, fixCoord_quad hA, fixCoord_lin, fixCoord_C,
    polynomial, hlin, childConstant, map_add, map_add]
  ring

end Restriction

section Alternatives

open scoped Matrix

variable {A : Matrix ι ι K} {b : ι → K}

/-- A separating linear functional on column vectors is represented
by the values it takes on the standard basis. -/
theorem dual_coordinates (f : (ι → K) →ₗ[K] K) :
    ∃ v : ι → K, ∀ x : ι → K, v ⬝ᵥ x = f x := by
  refine ⟨fun i => f ((Pi.basisFun K ι) i), fun x => ?_⟩
  have h := congrArg f ((Pi.basisFun K ι).sum_repr x)
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  exact (sum_congr rfl (fun i _ => mul_comm _ _)).trans h

/-- Outside the image, the class of `b` in the quotient is nonzero.
A functional taking that class to one supplies a kernel direction. -/
theorem kernel_witness (hA : A.IsSymm) (h : b ∉ LinearMap.range A.mulVecLin) :
    ∃ v, A *ᵥ v = 0 ∧ v ⬝ᵥ b = 1 := by
  classical
  let W := LinearMap.range A.mulVecLin
  have hb : W.mkQ b ≠ 0 := by
    rw [Submodule.mkQ_apply]
    exact mt (Submodule.Quotient.mk_eq_zero W).mp h
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hb
  obtain ⟨v, hv⟩ := dual_coordinates (g.comp W.mkQ)
  refine ⟨v, ?_, (hv b).trans hg⟩
  funext i
  have hw : A.mulVecLin (Pi.single i 1) ∈ W := ⟨_, rfl⟩
  have hz : W.mkQ (A.mulVecLin (Pi.single i 1)) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero W).mpr hw
  have hzero := hv (A.mulVecLin (Pi.single i 1))
  rw [LinearMap.comp_apply, hz, map_zero, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one] at hzero
  refine Eq.trans ?_ hzero
  exact sum_congr rfl fun j _ => by rw [Matrix.col_apply, hA.apply i j, mul_comm]

variable [CharZero K]

/-- The first witness can exist even when the matrix is singular. -/
theorem translation_witness (h : b ∈ LinearMap.range A.mulVecLin) :
    ∃ z, ∀ i, 2 * (A *ᵥ z) i = b i := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨(2 : K)⁻¹ • y, fun i => ?_⟩
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
  exact mul_inv_cancel_left₀ two_ne_zero _

theorem alternatives (hA : A.IsSymm) (b : ι → K) :
    (∃ z, ∀ i, 2 * (A *ᵥ z) i = b i) ∨ (∃ v, A *ᵥ v = 0 ∧ v ⬝ᵥ b = 1) := by
  by_cases h : b ∈ LinearMap.range A.mulVecLin
  · exact .inl (translation_witness h)
  · exact .inr (kernel_witness hA h)

end Alternatives

section Powers

/-- The divided powers occurring in the exponential Taylor polynomial. -/
def scaledPower (p : MvPolynomial ι K) (j : ℕ) : MvPolynomial ι K :=
  C (j.factorial : K)⁻¹ * p ^ j

/-- The preceding divided power, taken to be zero at order zero. -/
def priorPower (p : MvPolynomial ι K) : ℕ → MvPolynomial ι K
  | 0 => 0
  | j + 1 => scaledPower p j

/-- Normalized moments of the current face. -/
def moment (p : MvPolynomial ι K) (j : ℕ) := cube (scaledPower p j)

/-- The convention at order zero removes any dependence on a negative index. -/
def previous (p : MvPolynomial ι K) (j : ℕ) := cube (priorPower p j)

theorem previous_zero (p : MvPolynomial ι K) : previous p 0 = 0 := by
  simp [previous, priorPower]

theorem previous_succ (p : MvPolynomial ι K) (j : ℕ) :
    previous p (j+1) = moment p j := rfl

theorem face_moment [DecidableEq ι] (p : MvPolynomial ι K) (j : ℕ) (i : ι) (t : K) :
    face i t (scaledPower p j) = moment (fixCoord i t p) j := by
  rw [face_apply, moment, scaledPower, scaledPower, map_mul, fixCoord_C, map_pow]

variable [CharZero K]

private theorem factorial_step (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    ((j+1).factorial : K)⁻¹ * (↑(j+1 : ℕ) : K) = (j.factorial : K)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j), mul_one]

omit [Fintype ι] in
theorem scaled_step (p : MvPolynomial ι K) (j : ℕ) :
    p * priorPower p j = C (j : K) * scaledPower p j := by
  cases j with
  | zero => simp [priorPower]
  | succ j =>
    rw [priorPower, scaledPower, scaledPower, pow_succ, ← factorial_step K j, map_mul]
    ring

omit [Fintype ι] in
theorem pderiv_scaled (p : MvPolynomial ι K) (j : ℕ) (i : ι) :
    pderiv i (scaledPower p j) = pderiv i p * priorPower p j := by
  cases j with
  | zero => simp [scaledPower, priorPower]
  | succ j =>
    rw [scaledPower, pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel, priorPower,
      scaledPower, ← factorial_step K j, map_mul, map_natCast]
    ring

theorem directional_scaled (p : MvPolynomial ι K) (j : ℕ)
    (f : ι → MvPolynomial ι K) :
    (∑ i, f i * pderiv i (scaledPower p j)) =
      (∑ i, f i * pderiv i p) * priorPower p j := by
  simp only [pderiv_scaled, sum_mul, mul_assoc]

open scoped Matrix

variable {A : Matrix ι ι K} {b z v : ι → K}

/-- Translate the radial field by `z`. Its divergence eliminates the first
moments of the individual coordinates before integration. -/
theorem translated_divergence (hA : A.IsSymm) (hz : ∀ i, 2 * (A *ᵥ z) i = b i)
    (c : K) (j : ℕ) :
    (∑ i, pderiv i ((X i + C (z i)) * scaledPower (polynomial A b c) j)) =
      C ((Fintype.card ι : K) + 2*j) * scaledPower (polynomial A b c) j -
        C (2*c - z ⬝ᵥ b) * priorPower (polynomial A b c) j := by
  simp only [pderiv_mul, map_add, pderiv_X_self, pderiv_C, add_zero, one_mul,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [directional_scaled, translated_euler hA hz, sub_mul, mul_assoc 2, scaled_step]
  simp only [map_mul, map_natCast, map_ofNat]
  ring

/-- A constant vector field in the kernel differentiates the next
divided power to the current one. -/
theorem kernel_derivative (hA : A.IsSymm) (hv : A *ᵥ v = 0) (hb : v ⬝ᵥ b = 1)
    (c : K) (j : ℕ) :
    (∑ i, C (v i) * pderiv i (scaledPower (polynomial A b c) (j+1))) =
      scaledPower (polynomial A b c) j := by
  rw [directional_scaled, kernel_direction hA hv hb, priorPower, one_mul]

end Powers

section Recurrences

open scoped Matrix

variable [DecidableEq ι] [CharZero K]
variable {A : Matrix ι ι K} {b z v : ι → K}

/-- The divergence theorem on a cube for polynomial vector fields. -/
theorem divergence (f : ι → MvPolynomial ι K) :
    cube (∑ i, pderiv i (f i)) = ∑ i, (face i 1 (f i) - face i 0 (f i)) := by
  simp only [map_sum, cube_pderiv]

/-- The upper-face term from the radial field and the two signed
boundary terms from its translation. -/
theorem translated_flux (z : ι → K) (p : MvPolynomial ι K) (j : ℕ) :
    cube (∑ i, pderiv i ((X i + C (z i)) * scaledPower p j)) =
      (∑ i, moment (fixCoord i 1 p) j) +
        ∑ i, z i * (moment (fixCoord i 1 p) j - moment (fixCoord i 0 p) j) := by
  rw [divergence, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [add_mul, map_add, face_X_mul, face_C_mul, face_moment]
  ring

/-- The image branch, including order zero and singular matrices with
the linear coefficient in the image. -/
theorem image_recurrence (hA : A.IsSymm) (hz : ∀ i, 2 * (A *ᵥ z) i = b i)
    (c : K) (j : ℕ) :
    let p := polynomial A b c
    ((Fintype.card ι : K) + 2*j) * moment p j =
      (∑ i, moment (fixCoord i 1 p) j) +
        (∑ i, z i * (moment (fixCoord i 1 p) j - moment (fixCoord i 0 p) j)) +
        (2*c - z ⬝ᵥ b) * previous p j := by
  have h := translated_flux z (polynomial A b c) j
  rw [translated_divergence hA hz, map_sub, cube_C_mul, cube_C_mul] at h
  exact sub_eq_iff_eq_add.mp h

/-- A kernel witness reduces the order-j moment to child moments of order
j+1. The children have one fewer free coordinate. -/
theorem kernel_recurrence (hA : A.IsSymm) (hv : A *ᵥ v = 0) (hb : v ⬝ᵥ b = 1)
    (c : K) (j : ℕ) :
    let p := polynomial A b c
    moment p j =
      ∑ i, v i * (moment (fixCoord i 1 p) (j+1) - moment (fixCoord i 0 p) (j+1)) := by
  intro p
  unfold moment
  rw [← kernel_derivative hA hv hb c j, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cube_C_mul, cube_pderiv, face_moment, face_moment]
  rfl

/-- In positive dimension the leading coefficient in the image branch
can always be divided out. -/
theorem leading_ne_zero (K : Type*) [Field K] [CharZero K] (ι : Type*) [Fintype ι]
    [Nonempty ι] (j : ℕ) : (Fintype.card ι : K) + 2*j ≠ 0 := by
  have h : Fintype.card ι + 2*j ≠ 0 := by positivity
  exact_mod_cast h

end Recurrences

section Evaluation

open MeasureTheory

theorem cube_C (a : K) : cube (C a : MvPolynomial ι K) = a := by
  rw [C_apply, cube_monomial]
  simp

theorem moment_C (c : K) (j : ℕ) :
    moment (C c : MvPolynomial ι K) j = c ^ j / j.factorial := by
  rw [moment, scaledPower, ← map_pow, ← map_mul, cube_C, div_eq_mul_inv, mul_comm]

/-- With no free variable left, the face is a point. -/
theorem vertex [IsEmpty ι] (A : Matrix ι ι K) (b : ι → K) (c : K) (j : ℕ) :
    moment (polynomial A b c) j = c ^ j / j.factorial := by
  simp [polynomial, quad, lin, moment_C]

/-- The normalized symbolic moment is exactly the integral of the
corresponding divided power under any complex realization. -/
theorem moment_integral (φ : K →+* ℂ) (p : MvPolynomial ι K) (j : ℕ) :
    φ (moment p j) = ∫ x in Set.Icc (0 : ι → ℝ) 1,
      (eval (fun i => (x i : ℂ)) (MvPolynomial.map φ p)) ^ j / j.factorial := by
  rw [moment, cube_integral]
  congr 1
  funext x
  rw [scaledPower, map_mul, map_pow, map_C, map_mul, eval_C, map_inv₀, map_natCast,
    map_pow, div_eq_mul_inv, mul_comm]

/-- Summing the moments recovers the integral of the entire truncated
exponential. This is an exact finite identity. -/
theorem taylor_integral (φ : K →+* ℂ) (p : MvPolynomial ι K) (N : ℕ) :
    φ (∑ j ∈ range (N+1), moment p j) = ∫ x in Set.Icc (0 : ι → ℝ) 1,
      ∑ j ∈ range (N+1), (eval (fun i => (x i : ℂ)) (MvPolynomial.map φ p)) ^ j /
        j.factorial := by
  have h : (∑ j ∈ range (N+1), moment p j) =
      cube (∑ j ∈ range (N+1), scaledPower p j) := by rw [map_sum]; rfl
  rw [h, cube_integral]
  congr 1
  funext x
  rw [map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [scaledPower, map_mul, map_pow, map_C, map_mul, eval_C, map_inv₀, map_natCast,
    map_pow, div_eq_mul_inv, mul_comm]

end Evaluation

section Recursion

open scoped Matrix
open scoped Classical

variable [CharZero K] [DecidableEq ι]

/-- A mathematical specification of the bounded recursion. Witnesses are
chosen abstractly. The implementation may find them by linear elimination.
A call outside the order budget or without fuel evaluates to zero. -/
def reduce (budget fuel : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : A.IsSymm)
    (b : ι → K) (c : K) (j : ℕ) : K :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if j + Fintype.card ι ≤ budget then
      if Fintype.card ι = 0 then c^j / j.factorial
      else
        let child (i : ι) (t : K) (k : ℕ) :=
          reduce budget fuel (childMatrix A i) (child_symmetric hA i)
            (childLinear A b i t) (childConstant A b c i t) k
        if h : b ∈ LinearMap.range A.mulVecLin then
          let z := (translation_witness h).choose
          let prev := if j = 0 then 0 else reduce budget fuel A hA b c (j-1)
          ((∑ i, child i 1 j) + (∑ i, z i * (child i 1 j - child i 0 j)) +
            (2*c - z ⬝ᵥ b) * prev) / ((Fintype.card ι : K) + 2*j)
        else
          let v := (kernel_witness hA h).choose
          ∑ i, v i * (child i 1 (j+1) - child i 0 (j+1))
    else 0
termination_by structural fuel

/-- Each dependency decreases twice the dimension plus the moment order.
The sum of the dimension and the order never increases. -/
theorem reduce_correct (budget fuel : ℕ) (A : Matrix ι ι K) (hA : A.IsSymm)
    (b : ι → K) (c : K) (j : ℕ) (hbudget : j + Fintype.card ι ≤ budget)
    (hfuel : 2 * Fintype.card ι + j < fuel) :
    reduce budget fuel A hA b c j = moment (polynomial A b c) j := by
  induction fuel generalizing ι c j with
  | zero => omega
  | succ fuel ih =>
    rw [reduce, if_pos hbudget]
    by_cases he : Fintype.card ι = 0
    · let := Fintype.card_eq_zero_iff.mp he
      rw [if_pos he, vertex]
    rw [if_neg he]
    let := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he)
    have child (i : ι) (t : K) (k : ℕ) (hk : k ≤ j+1) :
        reduce budget fuel (childMatrix A i) (child_symmetric hA i)
            (childLinear A b i t) (childConstant A b c i t) k =
          moment (fixCoord i t (polynomial A b c)) k := by
      have hlt := free_lt i
      rw [fixCoord_polynomial hA]
      exact ih _ _ _ _ _ (by omega) (by omega)
    by_cases h : b ∈ LinearMap.range A.mulVecLin
    · have hp : (if j = 0 then 0 else reduce budget fuel A hA b c (j-1)) =
          previous (polynomial A b c) j := by
        cases j with
        | zero => rw [if_pos rfl, previous_zero]
        | succ j =>
          rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, previous_succ]
          exact ih _ _ _ _ _ (by omega) (by omega)
      simp only [dif_pos h, hp, fun i t => child i t j (Nat.le_succ j)]
      rw [← image_recurrence hA (translation_witness h).choose_spec]
      exact mul_div_cancel_left₀ _ (leading_ne_zero K ι j)
    · simp only [dif_neg h, fun i t => child i t (j+1) le_rfl]
      obtain ⟨hv, hb⟩ := (kernel_witness hA h).choose_spec
      exact (kernel_recurrence hA hv hb c j).symm

omit [DecidableEq ι] [CharZero K] in
theorem eval_polynomial (φ : K →+* ℂ) (A : Matrix ι ι K) (b : ι → K) (c : K)
    (x : ι → ℝ) :
    eval (fun i => (x i : ℂ)) (MvPolynomial.map φ (polynomial A b c)) =
      (∑ i, (x i : ℂ) * ∑ k, φ (A i k) * (x k : ℂ)) +
      (∑ i, φ (b i) * (x i : ℂ)) + φ c := by
  simp only [polynomial, quad, lin, map_add, map_sum, map_mul, map_C, map_X,
    eval_C, eval_X]

open MeasureTheory

/-- Summing all entries computed at the root of the bounded recursion
gives the integral of the truncated exponential of the original quadratic. -/
theorem reduce_integral (φ : K →+* ℂ) (A : Matrix ι ι K) (hA : A.IsSymm)
    (b : ι → K) (c : K) (N : ℕ) :
    φ (∑ j ∈ range (N+1), reduce (N + Fintype.card ι) (2*Fintype.card ι + N + 1)
        A hA b c j) =
      ∫ x in Set.Icc (0 : ι → ℝ) 1,
        ∑ j ∈ range (N+1), ((∑ i, (x i : ℂ) * ∑ k, φ (A i k) * (x k : ℂ)) +
          (∑ i, φ (b i) * (x i : ℂ)) + φ c) ^ j / j.factorial := by
  have h := taylor_integral φ (polynomial A b c) N
  simp only [eval_polynomial] at h
  refine Eq.trans ?_ h
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  exact reduce_correct _ _ _ _ _ _ _ (by omega) (by omega)

end Recursion

section Denominator

theorem polynomial_degree (A : Matrix ι ι K) (b : ι → K) (c : K) :
    (polynomial A b c).totalDegree ≤ 2 := by
  have hlin (u : ι → K) : (lin u).totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  have hquad : (quad A).totalDegree ≤ 2 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_left (hlin (A i)) 1
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (totalDegree_add _ _).trans (max_le hquad ((hlin b).trans (by decide)))

/-- The common denominator through order `N` in dimension `l`,
given a common coefficient denominator `q`. -/
def denominator (q N l : ℕ) : ℕ :=
  q ^ N * N.factorial * ((2*N+1).factorial) ^ l

theorem denominator_pos {q : ℕ} (hq : 0 < q) (N l : ℕ) :
    0 < denominator q N l := by
  unfold denominator
  positivity

variable [CharZero K] {R : Type*} [CommRing R]

/-- Any common multiple of the one-variable monomial denominators works. -/
theorem cube_clear (φ : R →+* K) {f : MvPolynomial ι K} (g : MvPolynomial ι R)
    (r : K) (hg : MvPolynomial.map φ g = C r * f) (L : ℕ) (hf : f.totalDegree ≤ L)
    (U : ℕ) (hu : ∀ j ≤ L, j+1 ∣ U) :
    (U : K) ^ Fintype.card ι * (r * cube f) ∈ φ.range := by
  have hc (d : ι →₀ ℕ) : φ (coeff d g) = r * coeff d f := by
    rw [← coeff_map, hg, coeff_C_mul]
  rw [f.as_sum, map_sum, mul_sum, mul_sum]
  refine Subring.sum_mem _ fun d hd => ?_
  refine RingHom.mem_range.mpr ⟨coeff d g * ∏ i, (↑(U / (d i+1)) : R), ?_⟩
  have hdiv (i : ι) : d i + 1 ∣ U := by
    have hi := (le_degreeOf_of_mem_support i hd).trans ((degreeOf_le_totalDegree f i).trans hf)
    exact hu _ hi
  have hfactor (i : ι) : φ (↑(U / (d i+1)) : R) =
      (U : K) * ((d i : K)+1)⁻¹ := by
    rw [map_natCast, Nat.cast_div_charZero (hdiv i), Nat.cast_add_one, div_eq_mul_inv]
  rw [map_mul, hc, map_prod, cube_monomial]
  simp only [hfactor, prod_mul_distrib, prod_const, card_univ]
  ring

/-- The original factorial choice of common multiple. -/
theorem cube_denominator (φ : R →+* K) {f : MvPolynomial ι K} (g : MvPolynomial ι R)
    (r : K) (hg : MvPolynomial.map φ g = C r * f) (L : ℕ) (hf : f.totalDegree ≤ L) :
    ((L+1).factorial : K) ^ Fintype.card ι * (r * cube f) ∈ φ.range :=
  cube_clear φ g r hg L hf _ fun _ hj => Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ hj)

/-- The same denominator works at every Taylor order up to the cutoff. -/
theorem moment_denominator (φ : R →+* K) {p : MvPolynomial ι K}
    (hp : p.totalDegree ≤ 2) (q : ℕ) (g : MvPolynomial ι R)
    (hg : MvPolynomial.map φ g = C (q : K) * p) {N j : ℕ} (hj : j ≤ N) :
    (denominator q N (Fintype.card ι) : K) * moment p j ∈ φ.range := by
  have hpow : MvPolynomial.map φ (g ^ j) = C ((q : K) ^ j) * p ^ j := by
    rw [map_pow, hg, mul_pow, map_pow]
  have hdeg : (p ^ j).totalDegree ≤ 2*N :=
    (totalDegree_pow p j).trans ((Nat.mul_le_mul_left j hp).trans (by omega))
  have hc := cube_denominator φ (g ^ j) _ hpow (2*N) hdeg
  have hu : (q : K) ^ (N-j) * (↑(N.factorial / j.factorial) : K) ∈ φ.range := by
    exact RingHom.mem_range.mpr ⟨(q : R)^(N-j) * (↑(N.factorial / j.factorial) : R),
      by rw [map_mul, map_pow, map_natCast, map_natCast]⟩
  have hn : (q : K)^N = (q : K)^(N-j) * (q : K)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  convert φ.range.mul_mem hu hc using 1
  simp only [denominator, Nat.cast_mul, Nat.cast_pow, hn, moment, scaledPower, cube_C_mul,
    Nat.cast_div_charZero (Nat.factorial_dvd_factorial hj), div_eq_mul_inv]
  ring

/-- The integral of the entire Taylor polynomial has the asserted
denominator, without any denominator hypothesis on intermediate paths. -/
theorem taylor_denominator (φ : R →+* K) (A : Matrix ι ι K) (b : ι → K) (c : K)
    (q N : ℕ) (g : MvPolynomial ι R)
    (hg : MvPolynomial.map φ g = C (q : K) * polynomial A b c) :
    ∃ z : R, (denominator q N (Fintype.card ι) : K) *
      (∑ j ∈ range (N+1), moment (polynomial A b c) j) = φ z := by
  rw [mul_sum]
  have h := Subring.sum_mem φ.range (t := range (N+1))
    (f := fun j => (denominator q N (Fintype.card ι) : K) * moment (polynomial A b c) j)
    (fun j hj => moment_denominator φ (polynomial_degree A b c) q g hg
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  obtain ⟨z, hz⟩ := RingHom.mem_range.mp h
  exact ⟨z, hz.symm⟩

end Denominator

section TransitionRows

open scoped Matrix

/-- All faces use the same column size. Coordinates outside the local order
budget are padded with zero. -/
def column (M : ℕ) (p : MvPolynomial ι K) (j : Fin (M+1)) :=
  if j.val + Fintype.card ι ≤ M then moment p j.val else 0

/-- An entry of the input to a transition consists of the chosen coordinate,
the lower or upper endpoint, and the order on the child. -/
abbrev Entry (ι : Type*) (M : ℕ) := ι × Bool × Fin (M+1)

abbrev Row (ι K : Type*) [Field K] (M : ℕ) := (Entry ι M → K) →ₗ[K] K

def readChild (M : ℕ) (i : ι) (s : Bool) (j : ℕ) : Row ι K M :=
  if hj : j < M+1 then LinearMap.proj (i, s, ⟨j, hj⟩) else 0

def boundary [DecidableEq ι] (M : ℕ) (p : MvPolynomial ι K) (a : Entry ι M) :=
  column M (fixCoord a.1 (if a.2.1 then 1 else 0) p) a.2.2

theorem read_boundary [DecidableEq ι] (M : ℕ) (p : MvPolynomial ι K)
    (i : ι) (s : Bool) (j : ℕ) (h : j + Fintype.card (Free i) ≤ M) :
    readChild M i s j (boundary M p) = moment (fixCoord i (if s then 1 else 0) p) j := by
  rw [readChild, dif_pos (by omega), LinearMap.proj_apply]
  simp only [boundary, column, if_pos h]

/-- The boundary part on the right of the translated divergence identity. -/
def translatedRow (M : ℕ) (z : ι → K) (j : ℕ) : Row ι K M :=
  (∑ i, readChild M i true j) +
    ∑ i, z i • (readChild M i true j - readChild M i false j)

/-- Eliminate moments in increasing order. The resulting row is a linear
functional of child columns only. -/
def imageRow (M : ℕ) (z : ι → K) (d : K) : ℕ → Row ι K M
  | 0 => (Fintype.card ι : K)⁻¹ • translatedRow M z 0
  | j+1 => ((Fintype.card ι : K) + 2*↑(j+1 : ℕ))⁻¹ •
      (translatedRow M z (j+1) + d • imageRow M z d j)

def kernelRow (M : ℕ) (v : ι → K) (j : ℕ) : Row ι K M :=
  ∑ i, v i • (readChild M i true (j+1) - readChild M i false (j+1))

variable [DecidableEq ι] [CharZero K] {A : Matrix ι ι K} {b z v : ι → K}

theorem imageRow_correct [Nonempty ι] (hA : A.IsSymm)
    (hz : ∀ i, 2 * (A *ᵥ z) i = b i) (c : K) (M j : ℕ)
    (hj : j + Fintype.card ι ≤ M) :
    let p := polynomial A b c
    imageRow M z (2*c - z ⬝ᵥ b) j (boundary M p) = moment p j := by
  induction j with
  | zero =>
    have hr (i : ι) (s : Bool) := read_boundary M (polynomial A b c) i s 0
      (by have := free_lt i; omega)
    have he := image_recurrence hA hz c 0
    simp only [previous_zero, Nat.cast_zero, mul_zero, add_zero] at he
    simp only [imageRow, translatedRow, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.sub_apply, smul_eq_mul, hr, if_true, Bool.false_eq_true,
      if_false]
    rw [← he, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card ι : K) ≠ 0)]
  | succ j ih =>
    have hr (i : ι) (s : Bool) := read_boundary M (polynomial A b c) i s (j+1)
      (by have := free_lt i; omega)
    have he := image_recurrence hA hz c (j+1)
    simp only [previous_succ] at he
    simp only [imageRow, translatedRow, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.sub_apply, smul_eq_mul, hr, if_true, Bool.false_eq_true,
      if_false, ih (by omega)]
    rw [← he, inv_mul_cancel_left₀ (leading_ne_zero K ι (j+1))]

theorem kernelRow_correct (hA : A.IsSymm) (hv : A *ᵥ v = 0) (hb : v ⬝ᵥ b = 1)
    (c : K) (M j : ℕ) (hj : j + Fintype.card ι ≤ M) :
    let p := polynomial A b c
    kernelRow M v j (boundary M p) = moment p j := by
  have hr (i : ι) (s : Bool) := read_boundary M (polynomial A b c) i s (j+1)
    (by have := free_lt i; omega)
  simp only [kernelRow, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    smul_eq_mul, hr, if_true, Bool.false_eq_true, if_false]
  exact (kernel_recurrence hA hv hb c j).symm

end TransitionRows

section Matrices

open scoped Matrix Classical

variable [DecidableEq ι]

/-- Split a linear functional into one coefficient per face and order. -/
theorem row_expansion {M : ℕ} (r : Row ι K M) (x : Entry ι M → K) :
    r x = ∑ i, ((∑ k, r (Pi.single (i, false, k) 1) * x (i, false, k)) +
      ∑ k, r (Pi.single (i, true, k) 1) * x (i, true, k)) := by
  have h := congrArg r ((Pi.basisFun K (Entry ι M)).sum_repr x)
  simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at h
  rw [← h]
  simp only [Entry, Fintype.sum_prod_type, Fintype.sum_bool]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm]
  congr 1 <;> exact sum_congr rfl fun k _ => mul_comm _ _

variable [CharZero K]

/-- The row selected by the two cases of the recurrence. -/
def transferRow (M : ℕ) (A : Matrix ι ι K) (hA : A.IsSymm)
    (b : ι → K) (c : K) (j : Fin (M+1)) : Row ι K M :=
  if j.val + Fintype.card ι ≤ M then
    if h : b ∈ LinearMap.range A.mulVecLin then
      let z := (translation_witness h).choose
      imageRow M z (2*c - z ⬝ᵥ b) j.val
    else kernelRow M (kernel_witness hA h).choose j.val
  else 0

/-- One square matrix per child. The test `s = true` selects its upper endpoint. -/
def transition (M : ℕ) (A : Matrix ι ι K) (hA : A.IsSymm) (b : ι → K) (c : K)
    (i : ι) (s : Bool) : Matrix (Fin (M+1)) (Fin (M+1)) K :=
  Matrix.of fun j k => transferRow M A hA b c j (Pi.single (i, s, k) 1)

theorem transferRow_correct [Nonempty ι] (M : ℕ) (A : Matrix ι ι K) (hA : A.IsSymm)
    (b : ι → K) (c : K) (j : Fin (M+1)) :
    transferRow M A hA b c j (boundary M (polynomial A b c)) =
      column M (polynomial A b c) j := by
  unfold transferRow column
  split
  · next hj =>
      split
      · next h => exact imageRow_correct hA (translation_witness h).choose_spec c M j.val hj
      · next h =>
          obtain ⟨hv, hb⟩ := (kernel_witness hA h).choose_spec
          exact kernelRow_correct hA hv hb c M j.val hj
  · rfl

/-- Matrix identity for the padded moment column of a positive-dimensional face.
All columns have length `M+1`, with `M` the original order plus dimension. -/
theorem transition_correct [Nonempty ι] (M : ℕ) (A : Matrix ι ι K) (hA : A.IsSymm)
    (b : ι → K) (c : K) :
    let p := polynomial A b c
    column M p = ∑ i,
      ((transition M A hA b c i false) *ᵥ column M (fixCoord i 0 p) +
        (transition M A hA b c i true) *ᵥ column M (fixCoord i 1 p)) := by
  funext j
  rw [← transferRow_correct M A hA b c j, row_expansion]
  simp only [Finset.sum_apply, Pi.add_apply, Matrix.mulVec, dotProduct, transition, Matrix.of_apply,
    boundary, Bool.false_eq_true, if_true, if_false]

end Matrices

section Reindex

variable {κ : Type*} [Fintype κ]

theorem cube_rename (e : ι ≃ κ) (p : MvPolynomial ι K) :
    cube (rename e p) = cube p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial d a =>
    rw [rename_monomial, cube_monomial, cube_monomial]
    congr 1
    symm
    exact Fintype.prod_equiv e _ _ fun i => by rw [Finsupp.mapDomain_equiv_apply, e.symm_apply_apply]

theorem column_rename (e : ι ≃ κ) (p : MvPolynomial ι K) (M : ℕ) :
    column M (rename e p) = column M p := by
  funext j
  have h : scaledPower (rename e p) j.val = rename e (scaledPower p j.val) := by
    rw [scaledPower, scaledPower, map_mul, rename_C, map_pow]
  rw [column, column, moment, h, cube_rename, Fintype.card_congr e]
  rfl

/-- Relabelling the free coordinates has no effect on the padded column. -/
theorem column_congr (e : ι ≃ κ) (M : ℕ)
    {A : Matrix ι ι K} {A' : Matrix κ κ K} {b : ι → K} {b' : κ → K} {c c' : K}
    (ha : ∀ i j, A i j = A' (e i) (e j)) (hb : ∀ i, b i = b' (e i)) (hc : c = c') :
    column M (polynomial A b c) = column M (polynomial A' b' c') := by
  have hl (u : ι → K) (u' : κ → K) (h : ∀ i, u i = u' (e i)) :
      rename e (lin u) = lin u' := by
    rw [lin, map_sum, lin]
    exact Fintype.sum_equiv e _ _ (fun i => by rw [map_mul, rename_C, rename_X, h])
  have hq : rename e (quad A) = quad A' := by
    rw [quad, map_sum, quad]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [map_mul, rename_X, hl _ (A' (e i)) (ha i)]
  rw [← column_rename e, polynomial, map_add, map_add, hq, hl b b' hb, rename_C, hc]
  rfl

end Reindex

section IndexedFaces

variable {σ : Type*} [DecidableEq σ]

/-- Labels on a cube face are two sets. The set `S` contains the fixed
coordinates, and the subset `T` records those fixed to one. Starting from
the original coefficients avoids carrying a history of substitutions. -/
def activeMatrix (A : Matrix σ σ K) (J S : Finset σ) : Matrix ↥(J \ S) ↥(J \ S) K :=
  A.submatrix Subtype.val Subtype.val

def activeLinear (A : Matrix σ σ K) (b : σ → K) (J S T : Finset σ) (i : ↥(J \ S)) : K :=
  b i.val + 2 * ∑ k ∈ T, A i.val k

def activeConstant (A : Matrix σ σ K) (b : σ → K) (c : K) (T : Finset σ) : K :=
  c + (∑ i ∈ T, b i) + ∑ i ∈ T, ∑ k ∈ T, A i k

def activePolynomial (A : Matrix σ σ K) (b : σ → K) (c : K) (J S T : Finset σ) :
    MvPolynomial ↥(J \ S) K :=
  polynomial (activeMatrix A J S) (activeLinear A b J S T) (activeConstant A b c T)

def indexedColumn (M : ℕ) (A : Matrix σ σ K) (b : σ → K) (c : K) (J S T : Finset σ) :=
  column M (activePolynomial A b c J S T)

private def childEquiv {J S : Finset σ} (i : ↥(J \ S)) :
    Free i ≃ ↥(J \ insert i.val S) where
  toFun j := ⟨j.val.val, by
    obtain ⟨hj, hs⟩ := mem_sdiff.mp j.val.property
    have hji : j.val.val ≠ i.val := fun h => j.property (Subtype.ext h)
    exact mem_sdiff.mpr ⟨hj, by simp [hji, hs]⟩⟩
  invFun j :=
    have hj := mem_sdiff.mp j.property
    ⟨⟨j.val, mem_sdiff.mpr ⟨hj.1, fun h => hj.2 (mem_insert_of_mem h)⟩⟩,
      fun e => hj.2 (mem_insert.mpr (.inl (congrArg Subtype.val e)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {A : Matrix σ σ K} {J S T : Finset σ}

theorem lower_column (M : ℕ) (hA : A.IsSymm) (b : σ → K) (c : K)
    (i : ↥(J \ S)) :
    column M (fixCoord i 0 (activePolynomial A b c J S T)) =
      indexedColumn M A b c J (insert i.val S) T := by
  have hs : (activeMatrix A J S).IsSymm := hA.submatrix _
  rw [activePolynomial, fixCoord_polynomial hs, indexedColumn, activePolynomial]
  refine column_congr (childEquiv i) M (fun _ _ => rfl) (fun j => ?_) ?_
  · rw [childLinear, mul_zero, zero_mul, add_zero]
    rfl
  · simp [childConstant]

private theorem insert_constant (hA : A.IsSymm) (b : σ → K) (c : K)
    {i : σ} (hi : i ∉ T) :
    activeConstant A b c (insert i T) =
      activeConstant A b c T + (b i + 2 * ∑ k ∈ T, A i k) + A i i := by
  have hs : (∑ k ∈ T, A k i) = ∑ k ∈ T, A i k :=
    sum_congr rfl fun k _ => hA.apply i k
  simp only [activeConstant, sum_insert hi, sum_add_distrib, hs]
  ring

theorem upper_column (M : ℕ) (hA : A.IsSymm) (b : σ → K) (c : K) (ht : T ⊆ S)
    (i : ↥(J \ S)) :
    column M (fixCoord i 1 (activePolynomial A b c J S T)) =
      indexedColumn M A b c J (insert i.val S) (insert i.val T) := by
  have hs : (activeMatrix A J S).IsSymm := hA.submatrix _
  have hi : i.val ∉ T := fun h => (mem_sdiff.mp i.property).2 (ht h)
  rw [activePolynomial, fixCoord_polynomial hs, indexedColumn, activePolynomial]
  refine column_congr (childEquiv i) M (fun _ _ => rfl) (fun j => ?_) ?_
  · change (b j.val.val + 2 * ∑ k ∈ T, A j.val.val k) + 2*1*A i.val j.val.val =
      b j.val.val + 2 * ∑ k ∈ insert i.val T, A j.val.val k
    rw [sum_insert hi, hA.apply i.val j.val.val]
    ring
  · rw [insert_constant hA b c hi, childConstant, mul_one, one_pow, mul_one]
    rfl

variable [CharZero K]

/-- Square transition on a labelled face. The extra zero case only supplies
a value for an index outside the set of free coordinates. -/
def indexedTransition (M : ℕ) (A : Matrix σ σ K) (hA : A.IsSymm)
    (b : σ → K) (c : K) (J S T : Finset σ) (i : σ) (s : Bool) :
    Matrix (Fin (M+1)) (Fin (M+1)) K :=
  if hi : i ∈ J \ S then
    transition M (activeMatrix A J S) (hA.submatrix _)
      (activeLinear A b J S T) (activeConstant A b c T) ⟨i, hi⟩ s
  else 0

open scoped Matrix

/-- The two-set indexing agrees with the descending face-path recurrence.
No order of previous coordinate substitutions is part of an edge label. -/
theorem indexed_recurrence (M : ℕ) (hA : A.IsSymm) (b : σ → K) (c : K)
    (ht : T ⊆ S) (hs : (J \ S).Nonempty) :
    indexedColumn M A b c J S T = ∑ i ∈ J \ S,
      (indexedTransition M A hA b c J S T i false *ᵥ
         indexedColumn M A b c J (insert i S) T +
       indexedTransition M A hA b c J S T i true *ᵥ
         indexedColumn M A b c J (insert i S) (insert i T)) := by
  let := nonempty_coe_sort.mpr hs
  have he : (activeMatrix A J S).IsSymm := hA.submatrix _
  apply Eq.trans (transition_correct M (activeMatrix A J S) he
    (activeLinear A b J S T) (activeConstant A b c T))
  rw [← sum_coe_sort (J \ S)]
  refine sum_congr rfl fun i _ => ?_
  rw [indexedTransition, indexedTransition, dif_pos i.property, dif_pos i.property,
    ← lower_column M hA b c i, ← upper_column M hA b c ht i]
  rfl

omit [CharZero K] in
theorem indexed_root [Fintype σ] (M : ℕ) (A : Matrix σ σ K) (b : σ → K) (c : K) :
    indexedColumn M A b c univ ∅ ∅ = column M (polynomial A b c) := by
  let e : ↥((univ : Finset σ) \ ∅) ≃ σ :=
    ⟨Subtype.val, fun i => ⟨i, by simp⟩, fun _ => rfl, fun _ => rfl⟩
  rw [indexedColumn, activePolynomial]
  refine column_congr e M (fun _ _ => rfl) (fun i => ?_) ?_
  · simp [activeLinear, e]
  · simp [activeConstant]

/-- The input for a vertex depends only on the coordinates fixed to one. -/
def vertexColumn (M : ℕ) (A : Matrix σ σ K) (b : σ → K) (c : K)
    (T : Finset σ) (j : Fin (M+1)) : K :=
  activeConstant A b c T ^ j.val / j.val.factorial

omit [CharZero K] in
theorem indexed_vertex (M : ℕ) (A : Matrix σ σ K) (b : σ → K) (c : K) (J T : Finset σ) :
    indexedColumn M A b c J J T = vertexColumn M A b c T := by
  let : IsEmpty ↥(J \ J) := ⟨fun x => by simpa using x.property⟩
  funext j
  rw [indexedColumn, activePolynomial, column, if_pos (by
    rw [Fintype.card_eq_zero, add_zero]; exact Nat.le_of_lt_succ j.isLt), vertex]
  rfl

omit [CharZero K] in
theorem indexed_root_sum [Fintype σ] (A : Matrix σ σ K) (b : σ → K) (c : K) (N : ℕ) :
    (∑ j : Fin (N+1), indexedColumn (N + Fintype.card σ) A b c univ ∅ ∅
        ⟨j.val, by omega⟩) = ∑ j ∈ range (N+1), moment (polynomial A b c) j := by
  rw [indexed_root, ← Fin.sum_univ_eq_sum_range (moment (polynomial A b c))]
  refine sum_congr rfl fun j _ => ?_
  rw [column, if_pos (by dsimp; omega)]

end IndexedFaces

end FaceMoments
