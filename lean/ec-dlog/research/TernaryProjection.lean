import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ternary projection and simultaneous additive elimination

The field is not assumed perfect. The cubic multiplier `γ` is a separate
argument throughout elimination. Frobenius depth is tracked only for the
linear coefficients and the right-hand sides.

We prove the finite algebra for the first two sections of ternary.md.
No assertion about rational-function heights, approximation at poles,
or the time to evaluate the later sums is part of this file.
-/

noncomputable section

namespace ECIdentity.TernaryProjection

variable {K : Type*} [Field K]

theorem three_zero (K : Type*) [Field K] [CharP K 3] : (3 : K) = 0 := by
  simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 3

theorem two_ne_zero (K : Type*) [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  have h : ((2 : ℕ) : K) ≠ 0 := fun he =>
    (by decide : ¬ (3 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp he)
  simpa only [Nat.cast_ofNat] using h

theorem cube_injective [CharP K 3] : Function.Injective (fun x : K => x^3) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
  rw [sub_pow_char]
  exact sub_eq_zero.mpr h

/-! ### The initial Weierstrass equation -/

def short (a b c : K) : WeierstrassCurve K := ⟨0, a, 0, b, c⟩

def gammaStar (μ h ν : K) : K := 1 - μ*h^2 + ν*h^3

def coeff (γ μ h ν : K) : K := γ + μ*h^2 - ν*h^3

theorem coeff_target (μ h ν : K) : coeff (gammaStar μ h ν) μ h ν = 1 := by
  unfold coeff gammaStar
  ring

theorem short_delta [CharP K 3] (a b c : K) :
    (short a b c).Δ = a^2*b^2 - a^3*c - b^3 := by
  rw [WeierstrassCurve.Δ_of_char_three, WeierstrassCurve.b₂_of_char_three,
    WeierstrassCurve.b₄_of_char_three, WeierstrassCurve.b₈_of_char_three]
  simp only [short]
  linear_combination (3*b^3) * (three_zero K)

theorem target_delta [CharP K 3] (μ h ν : K) :
    (short (μ*h) μ ν).Δ = -μ^3 * gammaStar μ h ν := by
  rw [short_delta]
  unfold gammaStar
  ring

theorem monic_delta [CharP K 3] (γ μ h ν : K) :
    let C := coeff γ μ h ν
    (short (μ*h) (C*μ) (C^2*ν)).Δ = -C^2 * μ^3 * γ := by
  dsimp only
  rw [short_delta]
  unfold coeff
  ring

/-- In characteristic three, adding half the linear term means
subtracting that term. The residual identity also covers the inverse. -/
theorem complete_square [CharP K 3] (a₁ a₂ a₃ a₄ a₆ x y : K) :
    (y-(a₁*x+a₃))^2 -
      (x^3 + (a₂+a₁^2)*x^2 + (a₄-a₁*a₃)*x + (a₆+a₃^2)) =
    y^2 + (a₁*x+a₃)*y - (x^3 + a₂*x^2 + a₄*x + a₆) := by
  linear_combination (a₁*a₃*x - (a₁*x+a₃)*y) * (three_zero K)

theorem complete_square_delta [CharP K 3] (a₁ a₂ a₃ a₄ a₆ : K) :
    (WeierstrassCurve.mk a₁ a₂ a₃ a₄ a₆).Δ =
      (short (a₂+a₁^2) (a₄-a₁*a₃) (a₆+a₃^2)).Δ := by
  simp only [WeierstrassCurve.Δ_of_char_three, WeierstrassCurve.b₂_of_char_three,
    WeierstrassCurve.b₄_of_char_three, WeierstrassCurve.b₈_of_char_three, short]
  linear_combination (a₁*a₃*a₄*(a₁^2+a₂)^2) * (three_zero K)

def shiftedConstant (a b c r : K) : K := r^3 + a*r^2 + b*r + c

theorem translate [CharP K 3] (a b c r x : K) :
    (x+r)^3 + a*(x+r)^2 + b*(x+r) + c =
      x^3 + a*x^2 + (b-a*r)*x + shiftedConstant a b c r := by
  unfold shiftedConstant
  linear_combination (r*x*(x+r+a)) * (three_zero K)

theorem translate_delta [CharP K 3] (a b c r : K) :
    (short a (b-a*r) (shiftedConstant a b c r)).Δ = (short a b c).Δ := by
  rw [short_delta, short_delta]
  unfold shiftedConstant
  linear_combination (a*r*b*(b-a*r-a^2)) * (three_zero K)

/-- It suffices to try the two shifts zero and one. A zero quadratic
coefficient is allowed, including in the final normalized form. -/
theorem normalize [CharP K 3] {a b c : K} (hΔ : (short a b c).Δ ≠ 0) :
    ∃ r μ h ν : K, (r = 0 ∨ r = 1) ∧ μ ≠ 0 ∧ gammaStar μ h ν ≠ 0 ∧
      (short (μ*h) μ ν).Δ = (short a b c).Δ ∧
      ∀ x : K, (x+r)^3 + a*(x+r)^2 + b*(x+r) + c = x^3 + μ*h*x^2 + μ*x + ν := by
  have hs : ∃ r : K, (r = 0 ∨ r = 1) ∧ b-a*r ≠ 0 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro he
        exact hΔ (by simp [short_delta, he, hb])
      exact ⟨1, Or.inr rfl, by simp [hb, ha]⟩
    · exact ⟨0, Or.inl rfl, by simpa only [mul_zero, sub_zero] using hb⟩
  obtain ⟨r, hr, hn⟩ := hs
  let μ := b-a*r
  let h := a/μ
  let ν := shiftedConstant a b c r
  have hm : μ*h = a := mul_div_cancel₀ a hn
  have hd : (short (μ*h) μ ν).Δ = (short a b c).Δ := by
    rw [hm]
    exact translate_delta a b c r
  refine ⟨r, μ, h, ν, hr, hn, ?_, hd, fun x => ?_⟩
  · intro hg
    exact hΔ (by rw [← hd, target_delta, hg, mul_zero])
  · rw [hm]
    exact translate a b c r x

/-! ### The projective change of coordinates -/

/-- Cubic operator. The cubic multiplier is not part of the data that
need a Frobenius preimage. -/
def op (γ ℓ u : K) : K := γ*u^3 + ℓ*u

def linearCoeff (μ h W : K) : K := μ-h*W^2

def form (C μ h ν X Y Z : K) : K :=
  C*X^3 + μ*h*X^2*Z + μ*X*Z^2 + ν*Z^3 - Y^2*Z

def Plane (C μ h ν X Y : K) : Prop :=
  Y^2 = C*X^3 + μ*h*X^2 + μ*X + ν

def Monic (C μ h ν x y : K) : Prop :=
  y^2 = x^3 + μ*h*x^2 + C*μ*x + C^2*ν

/-- Full conversion of a smooth Weierstrass equation into the target
model, with the discriminant preserved. The displayed equivalence
uses the inverse horizontal shift and the forward vertical shift. -/
theorem normalize_general [CharP K 3] (a₁ a₂ a₃ a₄ a₆ : K)
    (hΔ : (WeierstrassCurve.mk a₁ a₂ a₃ a₄ a₆).Δ ≠ 0) :
    ∃ r μ h ν : K, (r = 0 ∨ r = 1) ∧ μ ≠ 0 ∧ gammaStar μ h ν ≠ 0 ∧
      (short (μ*h) μ ν).Δ = (WeierstrassCurve.mk a₁ a₂ a₃ a₄ a₆).Δ ∧
      ∀ x y : K, (y^2 + (a₁*(x+r)+a₃)*y = (x+r)^3+a₂*(x+r)^2+a₄*(x+r)+a₆) ↔
        Plane 1 μ h ν x (y-(a₁*(x+r)+a₃)) := by
  rw [complete_square_delta] at hΔ ⊢
  obtain ⟨r, μ, h, ν, hr, hm, hg, hd, he⟩ := normalize hΔ
  refine ⟨r, μ, h, ν, hr, hm, hg, hd, fun x y => ?_⟩
  rw [← sub_eq_zero, ← complete_square, he x, sub_eq_zero, Plane, one_mul]

/-- The identity is homogeneous, including points outside the affine chart. -/
theorem projective [CharP K 3] (γ μ h ν U W V : K) :
    form (coeff γ μ h ν) μ h ν U W (V+h*U) =
      γ*U^3 + μ*U*V^2 + ν*V^3 - W^2*(V+h*U) := by
  unfold form coeff
  linear_combination (h*U*(V+h*U)*(μ*U+ν*V)) * (three_zero K)

theorem projective_inverse [CharP K 3] (γ μ h ν X Y Z : K) :
    form (coeff γ μ h ν) μ h ν X Y Z =
      γ*X^3 + μ*X*(Z-h*X)^2 + ν*(Z-h*X)^3 - Y^2*Z := by
  simpa only [sub_add_cancel] using projective γ μ h ν X Y (Z-h*X)

/-- Clearing a nonzero denominator introduces exactly its third power. -/
theorem affine_chart (C μ h ν U W d : K) (hd : d ≠ 0) :
    Plane C μ h ν (U/d) (W/d) ↔ form C μ h ν U W d = 0 := by
  unfold Plane form
  field_simp
  constructor <;> intro he <;> linear_combination -he

theorem projection_iff [CharP K 3] (γ μ h ν U W : K) (hd : 1+h*U ≠ 0) :
    Plane (coeff γ μ h ν) μ h ν (U/(1+h*U)) (W/(1+h*U)) ↔
      op γ (linearCoeff μ h W) U = W^2 + (-ν) := by
  rw [affine_chart _ _ _ _ _ _ _ hd, projective]
  unfold op linearCoeff
  constructor <;> intro he <;> linear_combination he

theorem monic_scale (C μ h ν X Y : K) :
    (C*X)^3 + μ*h*(C*X)^2 + C*μ*(C*X) + C^2*ν - (C*Y)^2 =
      C^2 * form C μ h ν X Y 1 := by
  unfold form
  ring

theorem monic_iff (C μ h ν X Y : K) (hC : C ≠ 0) :
    Monic C μ h ν (C*X) (C*Y) ↔ Plane C μ h ν X Y := by
  unfold Monic Plane
  rw [eq_comm, ← sub_eq_zero, monic_scale, mul_eq_zero, or_iff_right (pow_ne_zero _ hC)]
  simp only [form, one_pow, mul_one, sub_eq_zero]
  exact eq_comm

/-- Inversion on the chart with denominator `1+h*U`. -/
theorem back_then_forward (h U W : K) (hd : 1+h*U ≠ 0) :
    let X := U/(1+h*U)
    let Y := W/(1+h*U)
    1-h*X = 1/(1+h*U) ∧ 1-h*X ≠ 0 ∧ X/(1-h*X) = U ∧ Y/(1-h*X) = W := by
  dsimp only
  have he : 1-h*(U/(1+h*U)) = 1/(1+h*U) := by field_simp; ring
  rw [he]
  exact ⟨rfl, div_ne_zero one_ne_zero hd, by rw [div_div_div_cancel_right₀ hd, div_one],
    by rw [div_div_div_cancel_right₀ hd, div_one]⟩

/-- Inversion on the chart with denominator `1-h*X`. -/
theorem forward_then_back (h X Y : K) (hd : 1-h*X ≠ 0) :
    let U := X/(1-h*X)
    let W := Y/(1-h*X)
    1+h*U = 1/(1-h*X) ∧ 1+h*U ≠ 0 ∧ U/(1+h*U) = X ∧ W/(1+h*U) = Y := by
  dsimp only
  have he : 1+h*(X/(1-h*X)) = 1/(1-h*X) := by field_simp; ring
  rw [he]
  exact ⟨rfl, div_ne_zero one_ne_zero hd, by rw [div_div_div_cancel_right₀ hd, div_one],
    by rw [div_div_div_cancel_right₀ hd, div_one]⟩

theorem forward_iff [CharP K 3] (γ μ h ν X Y : K) (hd : 1-h*X ≠ 0) :
    Plane (coeff γ μ h ν) μ h ν X Y ↔
      op γ (linearCoeff μ h (Y/(1-h*X))) (X/(1-h*X)) = (Y/(1-h*X))^2 + (-ν) := by
  obtain ⟨_, hn, hx, hy⟩ := forward_then_back h X Y hd
  rw [← projection_iff _ _ _ _ _ _ hn, hx, hy]

theorem reconstruct_monic [CharP K 3] (γ μ h ν U W : K)
    (hd : 1+h*U ≠ 0) (he : op γ (linearCoeff μ h W) U = W^2 + (-ν)) :
    let C := coeff γ μ h ν
    Monic C μ h ν (C*U/(1+h*U)) (C*W/(1+h*U)) := by
  have hp := (projection_iff γ μ h ν U W hd).mpr he
  dsimp only
  rw [mul_div_assoc, mul_div_assoc]
  unfold Monic
  rw [eq_comm, ← sub_eq_zero, monic_scale]
  have hz : form (coeff γ μ h ν) μ h ν (U/(1+h*U)) (W/(1+h*U)) 1 = 0 := by
    simp only [form, one_pow, mul_one, sub_eq_zero]
    exact hp.symm
  rw [hz, mul_zero]

theorem denominator_ell [CharP K 3] {μ h ν x y : K} (hd : 1-h*x ≠ 0)
    (hp : Plane 1 μ h ν x y) :
    linearCoeff μ h (y/(1-h*x)) * (1-h*x)^2 = μ-h*ν-h*x^3 := by
  calc
    _ = μ*(1-h*x)^2 - h*y^2 := by unfold linearCoeff; field_simp
    _ = _ := by
      unfold Plane at hp
      linear_combination (-h)*hp - (μ*h*x)*(three_zero K)

theorem denominator_exception {h x x' : K} (hx : 1-h*x = 0) (hx' : 1-h*x' = 0) :
    x = x' := by
  have hn : h ≠ 0 := by rintro rfl; simp at hx
  exact mul_left_cancel₀ hn ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hx'))

theorem ell_exception [CharP K 3] {μ h ν x x' : K} (hm : μ ≠ 0)
    (hx : μ-h*ν-h*x^3 = 0) (hx' : μ-h*ν-h*x'^3 = 0) : x = x' := by
  have hn : h ≠ 0 := by rintro rfl; simp [hm] at hx
  exact cube_injective (mul_left_cancel₀ hn ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hx')))

/-! ### Endpoint data and the separate cubic parameter -/

def interpolate (s : ℕ) (a b T : K) : K := a + (b-a) * T^(3^s)

def multiplier (γ₁ T : K) : K := γ₁*T

@[simp] theorem interpolate_zero (s : ℕ) (a b : K) : interpolate s a b 0 = a := by
  simp [interpolate]

@[simp] theorem interpolate_one (s : ℕ) (a b : K) : interpolate s a b 1 = b := by
  simp [interpolate]

theorem coeff_endpoints (s : ℕ) (μ h ν : K) :
    coeff (multiplier (gammaStar μ h ν) 0) (interpolate s 1 μ 0) (interpolate s 1 h 0) 0 = 1 ∧
    coeff (multiplier (gammaStar μ h ν) 1) (interpolate s 1 μ 1) (interpolate s 1 h 1) ν = 1 := by
  simp only [multiplier, mul_zero, mul_one, interpolate_zero, interpolate_one, coeff_target,
    and_true]
  simp [coeff]

/-- The factor remaining after removal of T from the discriminant. -/
def deltaFactor (γ₁ μ h ν T : K) : K :=
  -(coeff (multiplier γ₁ T) μ h ν)^2 * μ^3 * γ₁

theorem delta_factorization [CharP K 3] (γ₁ μ h ν T : K) :
    let C := coeff (multiplier γ₁ T) μ h ν
    (short (μ*h) (C*μ) (C^2*ν)).Δ = T * deltaFactor γ₁ μ h ν T := by
  dsimp only
  rw [monic_delta]
  unfold deltaFactor multiplier
  ring

theorem delta_factor_zero {γ₁ : K} (hγ : γ₁ ≠ 0) :
    deltaFactor γ₁ 1 1 0 0 = -γ₁ ∧ deltaFactor γ₁ 1 1 0 0 ≠ 0 := by
  simp [deltaFactor, multiplier, coeff, hγ]

def startU (w : K) : K := w^2/(1-w^2)
def targetU (h x : K) : K := x/(1-h*x)
def targetW (h x y : K) : K := y/(1-h*x)

def Usable (μ h ν x y : K) : Prop :=
  Plane 1 μ h ν x y ∧ y ≠ 0 ∧ 1-h*x ≠ 0 ∧ linearCoeff μ h (targetW h x y) ≠ 0

theorem start_regular {w : K} (hp : w ≠ 1) (hm : w ≠ -1) : 1-w^2 ≠ 0 := by
  rw [show 1-w^2 = (1-w)*(1+w) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hp))
    (by intro he; apply hm; linear_combination he)

theorem start_initial {w : K} (hw : w ≠ 0) (hp : w ≠ 1) (hm : w ≠ -1) :
    linearCoeff 1 1 w ≠ 0 ∧ op 0 (linearCoeff 1 1 w) (startU w) = w^2+0 ∧
    1+startU w = 1/(1-w^2) ∧ 1+startU w ≠ 0 ∧
    startU w/(1+startU w) = w^2 ∧ w/(1+startU w) = (1-w^2)*w ∧ (1-w^2)*w ≠ 0 := by
  have hd := start_regular hp hm
  have he : 1+startU w = 1/(1-w^2) := by unfold startU; field_simp; ring
  refine ⟨by simpa only [linearCoeff, one_mul] using hd, ?_, he, ?_, ?_, ?_, mul_ne_zero hd hw⟩
  · simp only [op, zero_mul, zero_add, linearCoeff, one_mul, startU, add_zero]
    exact mul_div_cancel₀ _ hd
  · rw [he]
    exact div_ne_zero one_ne_zero hd
  · rw [he, startU, div_div_div_cancel_right₀ hd, div_one]
  · rw [he]
    field_simp

theorem target_initial [CharP K 3] {μ h ν x y : K} (hp : Usable μ h ν x y) :
    let U := targetU h x
    let W := targetW h x y
    W ≠ 0 ∧ linearCoeff μ h W ≠ 0 ∧
      op (gammaStar μ h ν) (linearCoeff μ h W) U = W^2 + (-ν) ∧
      1+h*U = 1/(1-h*x) ∧ 1+h*U ≠ 0 ∧ U/(1+h*U) = x ∧ W/(1+h*U) = y := by
  obtain ⟨hcurve, hy, hd, hl⟩ := hp
  refine ⟨div_ne_zero hy hd, hl, ?_, forward_then_back h x y hd⟩
  apply (forward_iff _ _ _ _ _ _ hd).mp
  rwa [coeff_target]

theorem nodal_model [CharP K 3] (x y : K) :
    Monic 1 1 1 0 x y ↔ y^2 = x*(x-1)^2 := by
  have he : x^3 + (1:K)*1*x^2 + 1*1*x + 1^2*0 = x*(x-1)^2 := by
    linear_combination (x^2) * (three_zero K)
  rw [Monic, he]

theorem nodal_translation [CharP K 3] (x y : K) :
    let X := x-1
    let Y := y-X/2
    Y^2 + X*Y - X^3 = y^2 - x*(x-1)^2 := by
  dsimp only
  have he : (x-1)/2 = -(x-1) := by
    apply (div_eq_iff (two_ne_zero K)).mpr
    linear_combination (x-1) * (three_zero K)
  rw [he]
  linear_combination ((x-1)*(y+x-1)) * (three_zero K)

theorem op_add [CharP K 3] (γ ℓ u v : K) :
    op γ ℓ (u+v) = op γ ℓ u + op γ ℓ v := by
  unfold op
  rw [add_pow_char _ _ 3]
  ring

theorem op_sub [CharP K 3] (γ ℓ u v : K) :
    op γ ℓ (u-v) = op γ ℓ u - op γ ℓ v := by
  unfold op
  rw [sub_pow_char]
  ring

/-! ### Scalar elimination with the same cubic multiplier on both sides -/

def defect (γ ℓ R A U : K) : K := op γ ℓ U - (R+A)

theorem defect_zero (γ ℓ R A U : K) : defect γ ℓ R A U = 0 ↔ op γ ℓ U = R+A :=
  sub_eq_zero

/-- Exact difference of two residuals, including the common unknown A.
There is no division by γ, and the identity includes γ = 0. -/
theorem elimination_identity [CharP K 3] {ℓ ℓp d : K} (hd : d ≠ 0)
    (hr : d^3 = ℓ-ℓp) (γ R Rp A Up Z : K) :
    defect γ ℓ R A (Up+d*Z) =
      defect γ ℓp Rp A Up + d^3 * defect γ (ℓ/d^2) ((R-Rp)/d^3) (-Up) Z := by
  have he : d^3*(ℓ/d^2) = d*ℓ := by field_simp
  have hf : d^3*((R-Rp)/d^3) = R-Rp := mul_div_cancel₀ _ (pow_ne_zero _ hd)
  unfold defect op
  rw [add_pow_char _ _ 3, mul_pow]
  linear_combination -Up*hr - Z*he + hf

theorem eliminate_iff [CharP K 3] {γ ℓ ℓp R Rp A U Up d : K} (hd : d ≠ 0)
    (hr : d^3 = ℓ-ℓp) (hp : op γ ℓp Up = Rp+A) :
    op γ ℓ U = R+A ↔ op γ (ℓ/d^2) ((U-Up)/d) = (R-Rp)/d^3 + (-Up) := by
  have he := elimination_identity hd hr γ R Rp A Up ((U-Up)/d)
  rw [mul_div_cancel₀ _ hd, add_sub_cancel, (defect_zero _ _ _ _ _).mpr hp, zero_add] at he
  rw [← defect_zero, he, mul_eq_zero, or_iff_right (pow_ne_zero _ hd), defect_zero]

theorem reconstruct_row [CharP K 3] {γ ℓ ℓp R Rp B Z d : K} (hd : d ≠ 0)
    (hr : d^3 = ℓ-ℓp) (hz : op γ (ℓ/d^2) Z = (R-Rp)/d^3 + B) :
    op γ ℓ (-B+d*Z) = R+(op γ ℓp (-B)-Rp) := by
  have hp : op γ ℓp (-B) = Rp + (op γ ℓp (-B)-Rp) := by ring
  apply (eliminate_iff hd hr hp).mpr
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd, neg_neg]
  exact hz

/-! ### Arbitrarily many simultaneous equations -/

/-- The coefficient data deliberately exclude γ. -/
structure Rows (K : Type*) (n : ℕ) where
  lin : Fin n → K
  rhs : Fin n → K

/-- One additive equation for each input point. -/
def rowsOf {n : ℕ} (μ h : K) (W : Fin n → K) : Rows K n :=
  ⟨fun i => linearCoeff μ h (W i), fun i => (W i)^2⟩

namespace Rows

variable {n : ℕ}

def Solves (S : Rows K n) (γ A : K) (U : Fin n → K) : Prop :=
  ∀ i, op γ (S.lin i) (U i) = S.rhs i + A

def Solutions (S : Rows K n) (γ : K) :=
  {q : K × (Fin n → K) // S.Solves γ q.1 q.2}

def Pivot (S : Rows K (n+1)) (d : Fin n → K) : Prop :=
  ∀ i, d i ≠ 0 ∧ (d i)^3 = S.lin i.succ - S.lin 0

def drop (S : Rows K (n+1)) (d : Fin n → K) : Rows K n where
  lin i := S.lin i.succ / (d i)^2
  rhs i := (S.rhs i.succ - S.rhs 0) / (d i)^3

def down (d : Fin n → K) (U : Fin (n+1) → K) (i : Fin n) : K :=
  (U i.succ - U 0) / d i

def up (d : Fin n → K) (B : K) (Z : Fin n → K) : Fin (n+1) → K :=
  Fin.cons (-B) (fun i => -B + d i * Z i)

def recoverA (S : Rows K (n+1)) (γ B : K) : K :=
  op γ (S.lin 0) (-B) - S.rhs 0

variable {S : Rows K (n+1)} {d : Fin n → K} {γ A B : K}
variable {U : Fin (n+1) → K} {Z : Fin n → K}

theorem forward [CharP K 3] (hd : S.Pivot d) (h : S.Solves γ A U) :
    (S.drop d).Solves γ (-U 0) (down d U) := by
  intro i
  exact (eliminate_iff (hd i).1 (hd i).2 (h 0)).mp (h i.succ)

theorem backward [CharP K 3] (hd : S.Pivot d) (h : (S.drop d).Solves γ B Z) :
    S.Solves γ (S.recoverA γ B) (up d B Z) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [up, Fin.cons_zero, recoverA]
    ring
  | succ i =>
    rw [up, Fin.cons_succ, recoverA]
    exact reconstruct_row (hd i).1 (hd i).2 (h i)

theorem up_down (hd : S.Pivot d) (U : Fin (n+1) → K) :
    up d (-U 0) (down d U) = U := by
  funext i
  cases i using Fin.cases with
  | zero => rw [up, Fin.cons_zero, neg_neg]
  | succ i =>
    rw [up, Fin.cons_succ, neg_neg, down, mul_div_cancel₀ _ (hd i).1, add_sub_cancel]

theorem down_up (hd : S.Pivot d) (B : K) (Z : Fin n → K) : down d (up d B Z) = Z := by
  funext i
  rw [down, up, Fin.cons_succ, Fin.cons_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ (hd i).1]

theorem recoverA_eq (h : S.Solves γ A U) : S.recoverA γ (-U 0) = A := by
  rw [recoverA, neg_neg, h 0, add_sub_cancel_left]

/-- The full solution spaces are equivalent, even in a nonperfect field. -/
def reduceEquiv [CharP K 3] (hd : S.Pivot d) (γ : K) :
    S.Solutions γ ≃ (S.drop d).Solutions γ where
  toFun q := ⟨(-q.val.2 0, down d q.val.2), forward hd q.property⟩
  invFun q := ⟨(S.recoverA γ q.val.1, up d q.val.1 q.val.2), backward hd q.property⟩
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext (recoverA_eq q.property) (up_down hd q.val.2)
  right_inv q := by
    apply Subtype.ext
    exact Prod.ext (by simp [up]) (down_up hd q.val.1 q.val.2)

/-- At one remaining index the coordinate itself is an arbitrary parameter. -/
def lastEquiv (S : Rows K 1) (γ : K) : S.Solutions γ ≃ K where
  toFun q := q.val.2 0
  invFun U := ⟨(op γ (S.lin 0) U - S.rhs 0, fun _ => U), by
    intro i
    have hi : i = 0 := by omega
    rw [hi]
    dsimp only
    ring⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact sub_eq_iff_eq_add'.mpr (q.property 0)
    · funext i
      have hi : i = 0 := by omega
      rw [hi]
  right_inv _ := rfl

/-- A full chain of nonzero cube-root pivots. There is no pivot
condition at the final single equation. -/
def Reducible : {n : ℕ} → Rows K (n+1) → Prop
  | 0, _ => True
  | n+1, S => ∃ d : Fin (n+1) → K, S.Pivot d ∧ Reducible (S.drop d)

theorem parametrization [CharP K 3] (S : Rows K (n+1)) (h : S.Reducible) (γ : K) :
    Nonempty (S.Solutions γ ≃ K) := by
  induction n with
  | zero => exact ⟨lastEquiv S γ⟩
  | succ n ih =>
    obtain ⟨d, hd, hh⟩ := h
    obtain ⟨e⟩ := ih (S.drop d) hh
    exact ⟨(reduceEquiv hd γ).trans e⟩

end Rows

/-! ### Interpolating all input rows at once -/

def familyRows {n : ℕ} (s : ℕ) (T μ h : K) (w W : Fin n → K) : Rows K n :=
  rowsOf (interpolate s 1 μ T) (interpolate s 1 h T) (fun i => interpolate s (w i) (W i) T)

variable {n : ℕ}

theorem start_rows (s : ℕ) (γ₁ μ h : K) (w W : Fin n → K)
    (hw : ∀ i, w i ≠ 0 ∧ w i ≠ 1 ∧ w i ≠ -1) :
    (familyRows s 0 μ h w W).Solves (multiplier γ₁ 0) 0 (fun i => startU (w i)) ∧
      ∀ i, (familyRows s 0 μ h w W).lin i ≠ 0 := by
  simp only [familyRows, interpolate_zero, multiplier, mul_zero]
  have hh (i) := start_initial (hw i).1 (hw i).2.1 (hw i).2.2
  exact ⟨fun i => (hh i).2.1, fun i => (hh i).1⟩

theorem target_rows [CharP K 3] (s : ℕ) (μ h ν : K) (w x y : Fin n → K)
    (hp : ∀ i, Usable μ h ν (x i) (y i)) :
    let S := familyRows s 1 μ h w (fun i => targetW h (x i) (y i))
    S.Solves (multiplier (gammaStar μ h ν) 1) (-ν) (fun i => targetU h (x i)) ∧
      ∀ i, S.lin i ≠ 0 := by
  simp only [familyRows, interpolate_one, multiplier, mul_one]
  exact ⟨fun i => (target_initial (hp i)).2.2.1, fun i => (hp i).2.2.2⟩

theorem reconstruct_rows [CharP K 3] {γ μ h A : K} {W U : Fin n → K}
    (hsol : (rowsOf μ h W).Solves γ A U) (hd : ∀ i, 1+h*U i ≠ 0) :
    let C := coeff γ μ h (-A)
    ∀ i, Monic C μ h (-A) (C*U i/(1+h*U i)) (C*W i/(1+h*U i)) := by
  intro C i
  apply reconstruct_monic _ _ _ _ _ _ (hd i)
  rw [neg_neg]
  exact hsol i

/-! ### Descent of Frobenius depth -/

/-- A witness that an element is a `3^s`-th power in the given field.
This does not assert that the rational-function field itself is perfect. -/
def Depth (s : ℕ) (x : K) : Prop := ∃ a : K, a^(3^s : ℕ) = x

namespace Depth

variable {s : ℕ} {x y : K}

theorem one (s : ℕ) : Depth s (1 : K) := ⟨1, one_pow _⟩

theorem add [CharP K 3] (hx : Depth s x) (hy : Depth s y) : Depth s (x+y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u+v, add_pow_char_pow u v 3 s⟩

theorem sub [CharP K 3] (hx : Depth s x) (hy : Depth s y) : Depth s (x-y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u-v, sub_pow_char_pow u v s⟩

theorem mul (hx : Depth s x) (hy : Depth s y) : Depth s (x*y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u*v, mul_pow _ _ _⟩

theorem div (hx : Depth s x) (hy : Depth s y) : Depth s (x/y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u/v, div_pow _ _ _⟩

theorem pow (hx : Depth s x) (m : ℕ) : Depth s (x^m) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u^m, by rw [← pow_mul, Nat.mul_comm, pow_mul]⟩

theorem map {E : Type*} [Field E] (hx : Depth s x) (f : K →+* E) : Depth s (f x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨f u, (map_pow f u _).symm⟩

theorem peel (hx : Depth (s+1) x) : ∃ d : K, d^3 = x ∧ Depth s d := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u^(3^s : ℕ), by rw [pow_succ (3 : ℕ) s, pow_mul], u, rfl⟩

theorem lower (hx : Depth (s+1) x) : Depth s x := by
  obtain ⟨d, rfl, hd⟩ := hx.peel
  exact hd.pow 3

theorem finite [Finite K] [CharP K 3] (s : ℕ) (x : K) : Depth s x := by
  induction s generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ s ih =>
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective (cube_injective (K := K)) x
    obtain ⟨v, hv⟩ := ih u
    exact ⟨v, by rw [pow_succ, pow_mul, hv]; exact hu⟩

theorem interpolated [CharP K 3] (hx : Depth s x) (hy : Depth s y) (T : K) :
    Depth s (interpolate s x y T) :=
  hx.add ((hy.sub hx).mul ⟨T, rfl⟩)

end Depth

namespace Rows

def AtDepth (S : Rows K n) (s : ℕ) : Prop :=
  ∀ i, Depth s (S.lin i) ∧ Depth s (S.rhs i)

theorem starting_depth [CharP K 3] {k : Type*} [Field k] [CharP k 3] [Finite k]
    (f : k →+* K) (s : ℕ) (T : K) (μ h : k) (w W : Fin n → k) :
    (familyRows s T (f μ) (f h) (f ∘ w) (f ∘ W)).AtDepth s := by
  have hc (a : k) := (Depth.finite s a).map f
  have hμ := (Depth.one s).interpolated (hc μ) T
  have hh := (Depth.one s).interpolated (hc h) T
  intro i
  have hw := ((hc (w i)).interpolated (hc (W i)) T).pow 2
  exact ⟨hμ.sub (hh.mul hw), hw⟩

variable {S : Rows K (n+1)} {s : ℕ}

theorem pivot_at_depth [CharP K 3] (h : S.AtDepth (s+1))
    (hsep : ∀ i : Fin n, S.lin i.succ ≠ S.lin 0) :
    ∃ d : Fin n → K, S.Pivot d ∧ (∀ i, Depth s (d i)) ∧ (S.drop d).AtDepth s := by
  have he (i : Fin n) := ((h i.succ).1.sub (h 0).1).peel
  let d : Fin n → K := fun i => Classical.choose (he i)
  have hd (i) : (d i)^3 = S.lin i.succ - S.lin 0 ∧ Depth s (d i) :=
    Classical.choose_spec (he i)
  have hp : S.Pivot d := by
    intro i
    refine ⟨?_, (hd i).1⟩
    intro hz
    have hh := (hd i).1
    rw [hz, zero_pow (by decide : (3:ℕ) ≠ 0)] at hh
    exact hsep i (sub_eq_zero.mp hh.symm)
  refine ⟨d, hp, fun i => (hd i).2, ?_⟩
  intro i
  exact ⟨(h i.succ).1.lower.div ((hd i).2.pow 2),
    ((h i.succ).2.sub (h 0).2).lower.div ((hd i).2.pow 3)⟩

theorem pivot_unique [CharP K 3] {d d' : Fin n → K} (hd : S.Pivot d) (hd' : S.Pivot d') :
    d = d' := by
  funext i
  exact cube_injective ((hd i).2.trans (hd' i).2.symm)

end Rows

/-! ### Counting and avoiding bad choices at the zero endpoint -/

namespace Selection

open Finset

/-- The cubic equation obeyed by every preimage of b under a pivot a. -/
def fiberPolynomial (a b : K) : Polynomial K :=
  Polynomial.X^3 - Polynomial.C (b^3) * (Polynomial.X - Polynomial.C a)^2

theorem fiber_degree (a b : K) : (fiberPolynomial a b).natDegree = 3 := by
  have h := Polynomial.natDegree_C_mul_le (b^3) ((Polynomial.X - Polynomial.C a)^2)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h
  unfold fiberPolynomial
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_X_pow]
  exact h.trans_lt (by decide)

def squarePolynomial (a : K) : Polynomial K := Polynomial.X^2 - Polynomial.C a

theorem square_degree (a : K) : (squarePolynomial a).natDegree = 2 := by
  unfold squarePolynomial
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
  decide

variable [DecidableEq K]

def rootsOf (p : Polynomial K) : Finset K := p.roots.toFinset

lemma roots_card (p : Polynomial K) : (rootsOf p).card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

theorem square_fiber_bound (a : K) : (rootsOf (squarePolynomial a)).card ≤ 2 := by
  simpa only [square_degree] using roots_card (squarePolynomial a)

theorem cube_fiber_bound (a b : K) : (rootsOf (fiberPolynomial a b)).card ≤ 3 := by
  simpa only [fiber_degree] using roots_card (fiberPolynomial a b)

lemma square_mem {u a : K} (he : u^2 = a) : u ∈ rootsOf (squarePolynomial a) := by
  have hn : squarePolynomial a ≠ 0 := by
    intro h
    have := square_degree a
    rw [h, Polynomial.natDegree_zero] at this
    contradiction
  rw [rootsOf, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def]
  simp [squarePolynomial, he]

/-- Backwards propagation of bad inputs. The pole itself is forbidden at
each step and all other forbidden values pull back through a cubic. -/
def bad : List K → Finset K
  | [] => ∅
  | a :: ps => insert a ((bad ps).biUnion fun b => rootsOf (fiberPolynomial a b))

def geometric (n : ℕ) : ℕ := ∑ j ∈ range n, 3^j

lemma geometric_succ (n : ℕ) : geometric (n+1) = 3 * geometric n + 1 := by
  unfold geometric
  rw [sum_range_succ', mul_sum, pow_zero]
  simp only [pow_succ']

theorem bad_bound (ps : List K) : (bad ps).card ≤ geometric ps.length := by
  induction ps with
  | nil => simp [bad, geometric]
  | cons a ps ih =>
    rw [bad, List.length_cons, geometric_succ]
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _b ∈ bad ps, 3 := sum_le_sum fun b _ => cube_fiber_bound a b
      _ = 3 * (bad ps).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ih

def squarePreimage (s : Finset K) : Finset K :=
  s.biUnion fun a => rootsOf (squarePolynomial a)

lemma squarePreimage_card (s : Finset K) : (squarePreimage s).card ≤ 2*s.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ s, 2 := sum_le_sum fun a _ => square_fiber_bound a
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

def excluded (ws ps : List K) : Finset K :=
  ({0, 1, -1} : Finset K) ∪ squarePreimage (ws.map (fun x => x^2)).toFinset ∪
    squarePreimage ((bad ps).image fun a => 1-a)

def budget (n : ℕ) : ℕ := 3 + 2*n + 2*geometric n

theorem excluded_bound (ws ps : List K) (hl : ps.length = ws.length) :
    (excluded ws ps).card ≤ budget ws.length := by
  have h0 : ({0, 1, -1} : Finset K).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _)
  have h1 := (ws.map fun x => x^2).toFinset_card_le
  rw [List.length_map] at h1
  have h2 := card_image_le (s := bad ps) (f := fun a => 1-a)
  have h3 := bad_bound ps
  rw [hl] at h3
  unfold excluded budget
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h0
      ((squarePreimage_card _).trans (Nat.mul_le_mul_left _ h1))))
    ((squarePreimage_card _).trans (Nat.mul_le_mul_left _ (h2.trans h3))))

theorem allowed {ws ps : List K} {w : K} (h : w ∉ excluded ws ps) :
    (w ≠ 0 ∧ w ≠ 1 ∧ w ≠ -1) ∧ w^2 ∉ ws.map (fun x => x^2) ∧ 1-w^2 ∉ bad ps := by
  rw [excluded, mem_union, mem_union] at h
  have hf : w ∉ ({0, 1, -1} : Finset K) := fun hw => h (Or.inl (Or.inl hw))
  refine ⟨by simpa only [mem_insert, mem_singleton, not_or] using hf, ?_, ?_⟩
  · intro hw
    apply h
    exact Or.inl (Or.inr (mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hw, square_mem rfl⟩))
  · intro hw
    apply h
    exact Or.inr (mem_biUnion.mpr
      ⟨_, mem_image_of_mem (fun a => 1-a) hw, square_mem (by ring)⟩)

variable [Finite K] [CharP K 3]

/-- This inverse is used only on the finite constant field. -/
def root (x : K) : K :=
  Classical.choose (Finite.surjective_of_injective (cube_injective (K := K)) x)

omit [DecidableEq K] in
theorem root_cube (x : K) : (root x)^3 = x :=
  Classical.choose_spec (Finite.surjective_of_injective (cube_injective (K := K)) x)

omit [DecidableEq K] in
theorem root_ne {x : K} (hx : x ≠ 0) : root x ≠ 0 := by
  intro he
  have h := root_cube x
  rw [he, zero_pow (by decide : (3:ℕ) ≠ 0)] at h
  exact hx h.symm

def step (a u : K) : K := u / (root (u-a))^2

theorem fiber_mem {a u : K} (h : u ≠ a) :
    u ∈ rootsOf (fiberPolynomial a (step a u)) := by
  have hn : fiberPolynomial a (step a u) ≠ 0 := by
    intro he
    have hd := fiber_degree a (step a u)
    rw [he, Polynomial.natDegree_zero] at hd
    contradiction
  rw [rootsOf, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def]
  simp only [fiberPolynomial, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, step, div_pow]
  rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, root_cube, div_mul_cancel₀ _ (pow_ne_zero 2
    (sub_ne_zero.mpr h)), sub_self]

/-- The second list is the sequence of actual pivot values, not the
sequence before the preceding eliminations. -/
inductive Regular : List K → List K → Prop
  | nil : Regular [] []
  | cons {a : K} {xs ps : List K} (hne : ∀ x ∈ xs, x ≠ a)
      (tail : Regular (xs.map (step a)) ps) : Regular (a :: xs) (a :: ps)

omit [DecidableEq K] in
theorem Regular.length {xs ps : List K} (h : Regular xs ps) : ps.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih, List.length_map]

theorem Regular.append {xs ps : List K} {u : K} (h : Regular xs ps) (hu : u ∉ bad ps) :
    ∃ qs, Regular (xs ++ [u]) qs := by
  induction h generalizing u with
  | nil => exact ⟨[u], Regular.cons (by simp) Regular.nil⟩
  | @cons a xs ps hn _ ih =>
    have ha : u ≠ a := fun he => hu (by rw [bad, he]; exact mem_insert_self _ _)
    have ht : step a u ∉ bad ps := by
      intro hb
      apply hu
      rw [bad]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, hb, fiber_mem ha⟩)
    obtain ⟨qs, hq⟩ := ih ht
    refine ⟨a::qs, Regular.cons ?_ ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hn _ hx
      · exact (List.mem_singleton.mp hx).symm ▸ ha
    · change Regular ((xs ++ [u]).map (step a)) qs
      simpa only [List.map_append, List.map_singleton] using hq

end Selection

namespace Selection

open Finset

lemma budget_mono : Monotone budget := by
  intro m n h
  have hm : geometric m ≤ geometric n :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)
  unfold budget
  omega

variable [Finite K] [CharP K 3]

/-- Selection from any sufficiently large pool. After k choices the
excluded set has size at most `3 + 2*k + 2*∑ j<k, 3^j`. -/
theorem select_list (pool : Finset K) (m : ℕ) (hsize : ∀ j < m, budget j < pool.card) :
    ∃ ws ps : List K, ws.length = m ∧
      (∀ w ∈ ws, w ∈ pool ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ -1) ∧
      (ws.map fun w => w^2).Nodup ∧ Regular (ws.map fun w => 1-w^2) ps := by
  classical
  induction m with
  | zero => exact ⟨[], [], rfl, by simp, by simp, Regular.nil⟩
  | succ m ih =>
    obtain ⟨ws, ps, hl, hw, hd, hr⟩ := ih (fun j hj => hsize j (by omega))
    have hp : ps.length = ws.length := by simpa only [List.length_map] using hr.length
    have hcard := (excluded_bound ws ps hp).trans_lt (hsize ws.length (by omega))
    obtain ⟨w, hmem, hn⟩ := exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨hg, hsq, hbad⟩ := allowed hn
    obtain ⟨qs, hq⟩ := hr.append hbad
    refine ⟨ws ++ [w], qs, by simp [hl], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hw x hx
      · rw [List.mem_singleton.mp hx]
        exact ⟨hmem, hg⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨hsq, hd⟩
    · simpa only [List.map_append, List.map_singleton] using hq

omit [Finite K] [CharP K 3] [Field K] in
lemma as_vector (ws : List K) (hl : ws.length = n) : ∃ w : Fin n → K, List.ofFn w = ws := by
  subst n
  exact ⟨ws.get, List.ofFn_get _⟩

theorem select_vector (pool : Finset K) (hsize : budget n < pool.card) :
    ∃ (w : Fin (n+1) → K) (ps : List K),
      (∀ i, w i ∈ pool ∧ w i ≠ 0 ∧ w i ≠ 1 ∧ w i ≠ -1) ∧
      Function.Injective (fun i => (w i)^2) ∧ Regular (List.ofFn fun i => 1-(w i)^2) ps := by
  obtain ⟨ws, ps, hl, hw, hd, hr⟩ :=
    select_list pool (n+1) (fun j hj => (budget_mono (Nat.le_of_lt_succ hj)).trans_lt hsize)
  obtain ⟨w, rfl⟩ := as_vector ws hl
  rw [List.map_ofFn, List.nodup_ofFn] at hd
  rw [List.map_ofFn] at hr
  exact ⟨w, ps, fun i => hw _ (List.mem_ofFn.mpr ⟨i, rfl⟩), hd, hr⟩

end Selection

/-! ### Regular specialization of rational functions

A cross-multiplied identity at a point suffices because the numerator
and denominator of a RatFunc are coprime. This distinguishes a regular
zero from the value assigned by totalized evaluation at a pole.
-/

def Specializes (t : K) (x : RatFunc K) (a : K) : Prop :=
  x.num.eval t = a * x.denom.eval t

namespace Specializes

open Polynomial

variable {t a b : K} {x y : RatFunc K}

theorem denom (hx : Specializes t x a) : x.denom.eval t ≠ 0 := by
  intro hz
  obtain ⟨p, q, he⟩ := RatFunc.isCoprime_num_denom x
  have hh := congrArg (Polynomial.eval t) he
  unfold Specializes at hx
  rw [eval_add, eval_mul, eval_mul, hx, hz, mul_zero, mul_zero, mul_zero, add_zero,
    eval_one] at hh
  exact zero_ne_one hh

theorem evaluation (hx : Specializes t x a) : RatFunc.eval (RingHom.id K) t x = a := by
  rw [RatFunc.eval, eval₂_id, eval₂_id]
  exact (div_eq_iff hx.denom).mpr hx

theorem unique (hx : Specializes t x a) (hy : Specializes t x b) : a = b :=
  hx.evaluation.symm.trans hy.evaluation

theorem nonzero (hx : Specializes t x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (by simpa [Specializes, eq_comm] using hx)

theorem constant (t a : K) : Specializes t (RatFunc.C a) a := by simp [Specializes]

theorem variable_at (t : K) : Specializes t RatFunc.X t := by simp [Specializes]

theorem zero (t : K) : Specializes t 0 0 := by simp [Specializes]
theorem one (t : K) : Specializes t 1 1 := by simp [Specializes]

private theorem cross {p q : Polynomial K} (hr : x.num*q = p*x.denom)
    (hq : q.eval t ≠ 0) (hp : p.eval t = a*q.eval t) : Specializes t x a := by
  have hh := congrArg (Polynomial.eval t) hr
  rw [eval_mul, eval_mul, hp] at hh
  apply mul_right_cancel₀ hq
  rw [hh]
  ring

theorem add (hx : Specializes t x a) (hy : Specializes t y b) :
    Specializes t (x+y) (a+b) := by
  apply cross (RatFunc.num_denom_add x y)
  · rw [eval_mul]
    exact mul_ne_zero hx.denom hy.denom
  · unfold Specializes at hx hy
    rw [eval_add, eval_mul, eval_mul, eval_mul, hx, hy]
    ring

theorem neg (hx : Specializes t x a) : Specializes t (-x) (-a) := by
  apply cross (RatFunc.num_denom_neg x) hx.denom
  unfold Specializes at hx
  rw [eval_neg, hx, neg_mul]

theorem sub (hx : Specializes t x a) (hy : Specializes t y b) :
    Specializes t (x-y) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Specializes t x a) (hy : Specializes t y b) :
    Specializes t (x*y) (a*b) := by
  apply cross (RatFunc.num_denom_mul x y)
  · rw [eval_mul]
    exact mul_ne_zero hx.denom hy.denom
  · unfold Specializes at hx hy
    rw [eval_mul, eval_mul, hx, hy]
    ring

theorem pow (hx : Specializes t x a) (m : ℕ) : Specializes t (x^m) (a^m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact one _
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul hx

theorem inv (hx : Specializes t x a) (ha : a ≠ 0) : Specializes t x⁻¹ a⁻¹ := by
  have hq := RatFunc.num_ne_zero (hx.nonzero ha)
  have hr : (x⁻¹).num*x.num = x.denom*(x⁻¹).denom := by
    rw [RatFunc.num_mul_eq_mul_denom_iff hq, ← inv_div, RatFunc.num_div_denom]
  apply cross hr
  · exact (show x.num.eval t = a*x.denom.eval t from hx).symm ▸ mul_ne_zero ha hx.denom
  · unfold Specializes at hx
    rw [hx, inv_mul_cancel_left₀ ha]

theorem div (hx : Specializes t x a) (hy : Specializes t y b) (hb : b ≠ 0) :
    Specializes t (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

theorem interpolated (s : ℕ) (t a b : K) :
    Specializes t (interpolate s (RatFunc.C a) (RatFunc.C b) RatFunc.X) (interpolate s a b t) :=
  (constant t a).add (((constant t b).sub (constant t a)).mul ((variable_at t).pow _))

/-- A cube specializes to a cube only if the underlying element
specializes to the unique cube root. No non-pole assumption on x is needed. -/
theorem of_cube [CharP K 3] (hx : Specializes t (x^3) (a^3)) : Specializes t x a := by
  have hq : x.denom^3 ≠ 0 := pow_ne_zero _ (RatFunc.denom_ne_zero x)
  have hr : (x^3).num*x.denom^3 = x.num^3*(x^3).denom := by
    rw [RatFunc.num_mul_eq_mul_denom_iff hq, map_pow, map_pow, ← div_pow, RatFunc.num_div_denom]
  have hh := congrArg (Polynomial.eval t) hr
  have hd := hx.denom
  unfold Specializes at hx ⊢
  rw [eval_mul, eval_mul, eval_pow, eval_pow, hx] at hh
  apply cube_injective
  change (x.num.eval t)^3 = (a*x.denom.eval t)^3
  apply mul_right_cancel₀ hd
  rw [← hh, mul_pow]
  ring

end Specializes

/-! ### From regular constant pivots to rational elimination -/

namespace Rows

/-- Every pivot root in this chain is a unit at the zero endpoint.
No analogous assumption is made at one. -/
def UnitChain : {n : ℕ} → Rows (RatFunc K) (n+1) → Prop
  | 0, _ => True
  | n+1, S => ∃ d : Fin (n+1) → RatFunc K, S.Pivot d ∧
      (∀ i, ∃ a : K, a ≠ 0 ∧ Specializes 0 (d i) a) ∧ UnitChain (S.drop d)

theorem UnitChain.reducible {S : Rows (RatFunc K) (n+1)} (h : S.UnitChain) : S.Reducible := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨d, hd, _, ht⟩ := h
    exact ⟨d, hd, ih ht⟩

variable [Finite K] [CharP K 3]

theorem unit_chain (S : Rows (RatFunc K) (n+1)) (l : Fin (n+1) → K) (ps : List K)
    (hdepth : S.AtDepth (n+1)) (hval : ∀ i, Specializes 0 (S.lin i) (l i))
    (hreg : Selection.Regular (List.ofFn l) ps) : S.UnitChain := by
  induction n generalizing ps with
  | zero => trivial
  | succ n ih =>
    rw [List.ofFn_succ] at hreg
    cases hreg with
    | @cons a xs qs hne htail =>
      have hsep (i : Fin (n+1)) : l i.succ ≠ l 0 :=
        hne _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hsub (i : Fin (n+1)) := (hval i.succ).sub (hval 0)
      have hsep' (i : Fin (n+1)) : S.lin i.succ ≠ S.lin 0 :=
        sub_ne_zero.mp ((hsub i).nonzero (sub_ne_zero.mpr (hsep i)))
      obtain ⟨d, hd, _, hdepth'⟩ := S.pivot_at_depth hdepth hsep'
      let b : Fin (n+1) → K := fun i => Selection.root (l i.succ - l 0)
      have hb (i) : b i ≠ 0 := Selection.root_ne (sub_ne_zero.mpr (hsep i))
      have hd0 (i) : Specializes 0 (d i) (b i) := by
        apply Specializes.of_cube
        rw [(hd i).2, show (b i)^3 = l i.succ-l 0 from Selection.root_cube _]
        exact hsub i
      refine ⟨d, hd, fun i => ⟨b i, hb i, hd0 i⟩, ?_⟩
      rw [List.map_ofFn] at htail
      exact ih (S.drop d) (fun i => Selection.step (l 0) (l i.succ)) qs hdepth'
        (fun i => (hval i.succ).div ((hd0 i).pow 2) (pow_ne_zero _ (hb i))) htail

end Rows

/-- The constant field embeds by `RatFunc.C`. The parameter T is
`RatFunc.X` and the interpolation degree is `3^n`. -/
def rationalRows (μ h : K) (w W : Fin n → K) : Rows (RatFunc K) n :=
  familyRows n RatFunc.X (RatFunc.C μ) (RatFunc.C h) (RatFunc.C ∘ w) (RatFunc.C ∘ W)

theorem rational_rows_at (μ h t : K) (w W : Fin n → K) (i : Fin n) :
    Specializes t ((rationalRows μ h w W).lin i) ((familyRows n t μ h w W).lin i) ∧
    Specializes t ((rationalRows μ h w W).rhs i) ((familyRows n t μ h w W).rhs i) := by
  have hm := Specializes.interpolated n t 1 μ
  have hh := Specializes.interpolated n t 1 h
  rw [map_one] at hm hh
  have hw := (Specializes.interpolated n t (w i) (W i)).pow 2
  exact ⟨hm.sub (hh.mul hw), hw⟩

theorem rational_rows_zero (μ h : K) (w W : Fin n → K) (i : Fin n) :
    Specializes 0 ((rationalRows μ h w W).lin i) (1-(w i)^2) ∧
    Specializes 0 ((rationalRows μ h w W).rhs i) ((w i)^2) := by
  simpa only [familyRows, interpolate_zero, rowsOf, linearCoeff, one_mul]
    using rational_rows_at μ h 0 w W i

theorem rational_rows_one (μ h : K) (w W : Fin n → K) (i : Fin n) :
    Specializes 1 ((rationalRows μ h w W).lin i) (linearCoeff μ h (W i)) ∧
    Specializes 1 ((rationalRows μ h w W).rhs i) ((W i)^2) := by
  simpa only [familyRows, interpolate_one, rowsOf] using rational_rows_at μ h 1 w W i

/-- The choices at the zero endpoint suffice for a full rational
parametrization of the common additive system, with γ left arbitrary. -/
theorem rational_parametrization [Finite K] [CharP K 3]
    (pool : Finset K) (hsize : Selection.budget n < pool.card)
    (μ h : K) (W : Fin (n+1) → K) :
    ∃ w : Fin (n+1) → K,
      (∀ i, w i ∈ pool ∧ w i ≠ 0 ∧ w i ≠ 1 ∧ w i ≠ -1) ∧
      Function.Injective (fun i => (w i)^2) ∧
      (rationalRows μ h w W).UnitChain ∧
      ∀ γ : RatFunc K, Nonempty ((rationalRows μ h w W).Solutions γ ≃ RatFunc K) := by
  obtain ⟨w, ps, hw, hinj, hreg⟩ := Selection.select_vector pool hsize
  have hdepth : (rationalRows μ h w W).AtDepth (n+1) :=
    Rows.starting_depth RatFunc.C (n+1) RatFunc.X μ h w W
  have hc := Rows.unit_chain (rationalRows μ h w W) (fun i => 1-(w i)^2) ps hdepth
    (fun i => (rational_rows_zero μ h w W i).1) hreg
  exact ⟨w, hw, hinj, hc, Rows.parametrization _ hc.reducible⟩

/-! ### The actual coefficient γ and both endpoint systems -/

def rationalGamma (γ₁ : K) : RatFunc K := multiplier (RatFunc.C γ₁) RatFunc.X

def moving (s : ℕ) (a b : K) : RatFunc K :=
  interpolate s (RatFunc.C a) (RatFunc.C b) RatFunc.X

theorem gamma_degree {γ₁ : K} (hγ : γ₁ ≠ 0) : (rationalGamma γ₁).intDegree = 1 := by
  have hc : RatFunc.C γ₁ ≠ 0 := (Specializes.constant 0 γ₁).nonzero hγ
  rw [rationalGamma, multiplier, RatFunc.intDegree_mul hc RatFunc.X_ne_zero,
    RatFunc.intDegree_C, RatFunc.intDegree_X, zero_add]

/-- One cannot apply the coefficient descent to the cubic multiplier:
its degree at infinity is one, whereas every nonzero cube has degree
divisible by three. -/
theorem gamma_not_cube {γ₁ : K} (hγ : γ₁ ≠ 0) (z : RatFunc K) :
    z^3 ≠ rationalGamma γ₁ := by
  intro he
  have hd := gamma_degree hγ
  rw [← he] at hd
  have hz : z ≠ 0 := by
    intro hn
    simp [hn] at hd
  rw [pow_succ, pow_two, RatFunc.intDegree_mul (mul_ne_zero hz hz) hz,
    RatFunc.intDegree_mul hz hz] at hd
  omega

theorem gamma_at (γ₁ t : K) :
    Specializes t (rationalGamma γ₁) (γ₁*t) :=
  (Specializes.constant t γ₁).mul (Specializes.variable_at t)

@[simp] theorem moving_zero (s : ℕ) (a b : K) : Specializes 0 (moving s a b) a := by
  simpa only [moving, interpolate_zero] using Specializes.interpolated s 0 a b

@[simp] theorem moving_one (s : ℕ) (a b : K) : Specializes 1 (moving s a b) b := by
  simpa only [moving, interpolate_one] using Specializes.interpolated s 1 a b

/-- The two endpoint systems each have the specified initial solution.
The central equivalence concerns the entire rational solution space.
It does not claim that an arbitrary parameter satisfies the endpoint data. -/
theorem simultaneous_algebra [Finite K] [CharP K 3]
    (pool : Finset K) (hsize : Selection.budget n < pool.card)
    {μ h ν : K} (hΔ : (short (μ*h) μ ν).Δ ≠ 0)
    (x y : Fin (n+1) → K) (hp : ∀ i, Usable μ h ν (x i) (y i)) :
    let W := fun i => targetW h (x i) (y i)
    let γ₁ := gammaStar μ h ν
    (∀ z : RatFunc K, z^3 ≠ rationalGamma γ₁) ∧
    ∃ w : Fin (n+1) → K,
      (∀ i, w i ∈ pool ∧ w i ≠ 0 ∧ w i ≠ 1 ∧ w i ≠ -1) ∧
      Function.Injective (fun i => (w i)^2) ∧
      (rationalRows μ h w W).UnitChain ∧
      Nonempty ((rationalRows μ h w W).Solutions (rationalGamma γ₁) ≃ RatFunc K) ∧
      (familyRows (n+1) 0 μ h w W).Solves 0 0 (fun i => startU (w i)) ∧
      (familyRows (n+1) 1 μ h w W).Solves γ₁ (-ν) (fun i => targetU h (x i)) ∧
      ∀ i, (familyRows (n+1) 0 μ h w W).lin i ≠ 0 ∧
           (familyRows (n+1) 1 μ h w W).lin i ≠ 0 := by
  intro W γ₁
  have hg : γ₁ ≠ 0 := by
    intro he
    apply hΔ
    rw [target_delta, show gammaStar μ h ν = 0 from he, mul_zero]
  obtain ⟨w, hw, hi, hc, he⟩ := rational_parametrization pool hsize μ h W
  obtain ⟨hs, hs'⟩ := start_rows (n+1) γ₁ μ h w W (fun i => (hw i).2)
  obtain ⟨ht, ht'⟩ := target_rows (n+1) μ h ν w x y hp
  rw [multiplier, mul_zero] at hs
  rw [multiplier, mul_one] at ht
  exact ⟨gamma_not_cube hg, w, hw, hi, hc, he _, hs, ht, fun i => ⟨hs' i, ht' i⟩⟩

/-- The leading cubic coefficient after reconstructing the common
unknown A. Its sign is chosen so that `ν = -A`. -/
def movingC (s : ℕ) (μ h ν : K) (A : RatFunc K) : RatFunc K :=
  coeff (rationalGamma (gammaStar μ h ν)) (moving s 1 μ) (moving s 1 h) (-A)

theorem movingC_at {s : ℕ} {μ h ν t a : K} {A : RatFunc K} (ha : Specializes t A a) :
    Specializes t (movingC s μ h ν A)
      (coeff (gammaStar μ h ν * t) (interpolate s 1 μ t) (interpolate s 1 h t) (-a)) := by
  have hm := Specializes.interpolated s t 1 μ
  have hh := Specializes.interpolated s t 1 h
  exact ((gamma_at (gammaStar μ h ν) t).add (hm.mul (hh.pow 2))).sub (ha.neg.mul (hh.pow 3))

theorem movingC_zero (s : ℕ) (μ h ν : K) {A : RatFunc K} (ha : Specializes 0 A 0) :
    Specializes 0 (movingC s μ h ν A) 1 := by
  simpa [coeff] using (movingC_at (s := s) (μ := μ) (h := h) (ν := ν) ha)

theorem movingC_one (s : ℕ) (μ h ν : K) {A : RatFunc K} (ha : Specializes 1 A (-ν)) :
    Specializes 1 (movingC s μ h ν A) 1 := by
  simpa only [mul_one, interpolate_one, neg_neg, coeff_target]
    using (movingC_at (s := s) (μ := μ) (h := h) (ν := ν) ha)

/-- A simple zero in the precise sense of T times a regular unit. -/
theorem simple_delta [CharP K 3] (s : ℕ) (μ h ν : K) {A : RatFunc K}
    (hγ : gammaStar μ h ν ≠ 0) (ha : Specializes 0 A 0) :
    let C := movingC s μ h ν A
    let M := moving s 1 μ
    let H := moving s 1 h
    ∃ G : RatFunc K, (short (M*H) (C*M) (C^2*(-A))).Δ = RatFunc.X * G ∧
      Specializes 0 G (-gammaStar μ h ν) ∧ G ≠ 0 := by
  intro C M H
  let G := -C^2 * M^3 * RatFunc.C (gammaStar μ h ν)
  have hg : Specializes 0 G (-gammaStar μ h ν) := by
    have ht := (((movingC_zero s μ h ν ha).pow 2).neg.mul ((moving_zero s 1 μ).pow 3)).mul
      (Specializes.constant 0 (gammaStar μ h ν))
    simpa only [G, C, M, one_pow, neg_mul, one_mul] using ht
  refine ⟨G, ?_, hg, hg.nonzero (neg_ne_zero.mpr hγ)⟩
  exact delta_factorization (RatFunc.C (gammaStar μ h ν)) M H (-A) RatFunc.X

/-! ### Coordinate evaluation, conditional only on the endpoint data -/

theorem specializes_coord {t c h u v : K} {C H U V : RatFunc K}
    (hc : Specializes t C c) (hh : Specializes t H h) (hu : Specializes t U u)
    (hv : Specializes t V v) (hd : 1+h*u ≠ 0) :
    Specializes t (C*V/(1+H*U)) (c*v/(1+h*u)) :=
  (hc.mul hv).div ((Specializes.one t).add (hh.mul hu)) hd

/-- If a reconstructed solution has the prescribed endpoint values, its
rational coordinates have no poles there and give the intended points.
Producing that particular parameter in the presence of poles at one
requires the approximation argument outside the first two sections. -/
theorem endpoint_coordinates {μ h ν x y w : K} (s : ℕ) {A U : RatFunc K}
    (hp : Usable μ h ν x y) (hw : w ≠ 0) (hw₁ : w ≠ 1) (hw₂ : w ≠ -1)
    (ha₀ : Specializes 0 A 0) (ha₁ : Specializes 1 A (-ν))
    (hu₀ : Specializes 0 U (startU w)) (hu₁ : Specializes 1 U (targetU h x)) :
    let C := movingC s μ h ν A
    let H := moving s 1 h
    let W := moving s w (targetW h x y)
    let D := 1+H*U
    D ≠ 0 ∧ Specializes 0 D (1/(1-w^2)) ∧ Specializes 1 D (1/(1-h*x)) ∧
      Specializes 0 (C*U/D) (w^2) ∧ Specializes 0 (C*W/D) ((1-w^2)*w) ∧
      Specializes 1 (C*U/D) x ∧ Specializes 1 (C*W/D) y := by
  intro C H W D
  obtain ⟨_, _, hd, _, hx, hy, _⟩ := start_initial hw hw₁ hw₂
  obtain ⟨ht, ht', hxt, hyt⟩ := forward_then_back h x y hp.2.2.1
  have hz : 1+1*startU w ≠ 0 := by rwa [one_mul]
  have hzero := (Specializes.one 0).add ((moving_zero s 1 h).mul hu₀)
  have hone := (Specializes.one 1).add ((moving_one s 1 h).mul hu₁)
  have hD := hzero.nonzero hz
  rw [one_mul, hd] at hzero
  rw [targetU, ht] at hone
  have hX₀ := specializes_coord (movingC_zero s μ h ν ha₀) (moving_zero s 1 h) hu₀ hu₀ hz
  have hY₀ := specializes_coord (movingC_zero s μ h ν ha₀) (moving_zero s 1 h) hu₀
    (moving_zero s w (targetW h x y)) hz
  have hX₁ := specializes_coord (movingC_one s μ h ν ha₁) (moving_one s 1 h) hu₁ hu₁ ht'
  have hY₁ := specializes_coord (movingC_one s μ h ν ha₁) (moving_one s 1 h) hu₁
    (moving_one s w (targetW h x y)) ht'
  rw [one_mul, hx] at hX₀
  rw [one_mul, one_mul, hy] at hY₀
  rw [one_mul, targetU, hxt] at hX₁
  rw [one_mul, targetW, targetU, hyt] at hY₁
  exact ⟨hD, hzero, hone, hX₀, hY₀, hX₁, hY₁⟩

theorem rational_point [CharP K 3] {μ h ν : K} {w W : Fin n → K}
    {A : RatFunc K} {U : Fin n → RatFunc K}
    (hs : (rationalRows μ h w W).Solves (rationalGamma (gammaStar μ h ν)) A U)
    (hw : ∀ i, w i ≠ 1 ∧ w i ≠ -1)
    (hu : ∀ i, Specializes 0 (U i) (startU (w i))) :
    let C := movingC n μ h ν A
    let M := moving n 1 μ
    let H := moving n 1 h
    ∀ i, Monic C M H (-A) (C*U i/(1+H*U i)) (C*moving n (w i) (W i)/(1+H*U i)) := by
  intro C M H i
  have he : 1+startU (w i) = 1/(1-(w i)^2) := by
    have hd := start_regular (hw i).1 (hw i).2
    unfold startU
    field_simp
    ring
  have hn : 1+1*startU (w i) ≠ 0 := by
    rw [one_mul, he]
    exact div_ne_zero one_ne_zero (start_regular (hw i).1 (hw i).2)
  have hd := ((Specializes.one 0).add ((moving_zero n 1 h).mul (hu i))).nonzero hn
  apply reconstruct_monic _ _ _ _ _ _ hd
  rw [neg_neg]
  have hh : op (rationalGamma (gammaStar μ h ν))
      (linearCoeff M H (moving n (w i) (W i))) (U i) = (moving n (w i) (W i))^2 + A := by
    unfold M H moving
    rw [map_one]
    exact hs i
  exact hh

/-! ### The nodal parameter at the zero endpoint -/

def node (w : K) : K := (w-1)/(w+1)

theorem node_regular [CharP K 3] {w : K} (hw : w ≠ 0) (hp : w ≠ 1) (hm : w ≠ -1) :
    node w ≠ 0 ∧ 1-node w ≠ 0 ∧ 1+node w ≠ 0 := by
  have hd : w+1 ≠ 0 := by intro h; apply hm; linear_combination h
  have hl : 1-node w = 2/(w+1) := by unfold node; field_simp; ring
  have hr : 1+node w = 2*w/(w+1) := by unfold node; field_simp; ring
  rw [hl, hr]
  exact ⟨div_ne_zero (sub_ne_zero.mpr hp) hd, div_ne_zero (two_ne_zero K) hd,
    div_ne_zero (mul_ne_zero (two_ne_zero K) hw) hd⟩

theorem node_coordinates [CharP K 3] {w : K} (hm : w ≠ -1) :
    node w/(1-node w)^2 = w^2-1 ∧
    (node w)^2/(1-node w)^3 = (1-w^2)*w - (w^2-1)/2 := by
  have hd : w+1 ≠ 0 := by intro h; apply hm; linear_combination h
  have hl : 1-node w = 2/(w+1) := by unfold node; field_simp; ring
  have hhalf (a : K) : a/2 = -a := by
    apply (div_eq_iff (two_ne_zero K)).mpr
    linear_combination a * (three_zero K)
  have hz : node w/(1-node w) = -(w-1) := by
    rw [hl, node, div_div_div_cancel_right₀ hd, hhalf]
  have hx : node w/(1-node w)^2 = w^2-1 := by
    calc
      _ = (node w/(1-node w)) * (1/(1-node w)) := by
        rw [div_mul_div_comm, sq, mul_one]
      _ = _ := by rw [hz, hl, one_div_div, hhalf]; ring
  refine ⟨hx, ?_⟩
  calc
    _ = (node w/(1-node w)^2) * (node w/(1-node w)) := by
      rw [div_mul_div_comm, pow_succ (1-node w) 2, sq (node w)]
    _ = _ := by rw [hx, hz, hhalf]; ring

theorem node_separated [CharP K 3] {w z : K} (hw : w ≠ -1) (hz : z ≠ -1)
    (h : w^2 ≠ z^2) : node w ≠ node z ∧ node w * node z ≠ 1 := by
  have hw' : w+1 ≠ 0 := by intro he; apply hw; linear_combination he
  have hz' : z+1 ≠ 0 := by intro he; apply hz; linear_combination he
  constructor
  · intro he
    have hh := (div_eq_div_iff hw' hz').mp he
    apply h
    apply mul_left_cancel₀ (two_ne_zero K)
    linear_combination (w+z)*hh
  · intro he
    rw [node, node, div_mul_div_comm, div_eq_iff (mul_ne_zero hw' hz'), one_mul] at he
    apply h
    apply mul_left_cancel₀ (two_ne_zero K)
    linear_combination -(w-z)*he

theorem ordinate_regular [CharP K 3] {y : K} (x : K) (hy : y ≠ 0) :
    2*y ≠ 0 ∧ 2*(y-(x-1)/2) + (x-1) ≠ 0 := by
  have hd := two_ne_zero K
  have he : 2*(y-(x-1)/2) + (x-1) = 2*y := by
    rw [mul_sub, mul_div_cancel₀ _ hd, sub_add_cancel]
  rw [he]
  exact ⟨mul_ne_zero hd hy, mul_ne_zero hd hy⟩

end ECIdentity.TernaryProjection

#print axioms ECIdentity.TernaryProjection.three_zero
#print axioms ECIdentity.TernaryProjection.two_ne_zero
#print axioms ECIdentity.TernaryProjection.cube_injective
#print axioms ECIdentity.TernaryProjection.coeff_target
#print axioms ECIdentity.TernaryProjection.short_delta
#print axioms ECIdentity.TernaryProjection.target_delta
#print axioms ECIdentity.TernaryProjection.monic_delta
#print axioms ECIdentity.TernaryProjection.complete_square
#print axioms ECIdentity.TernaryProjection.complete_square_delta
#print axioms ECIdentity.TernaryProjection.translate
#print axioms ECIdentity.TernaryProjection.translate_delta
#print axioms ECIdentity.TernaryProjection.normalize
#print axioms ECIdentity.TernaryProjection.normalize_general
#print axioms ECIdentity.TernaryProjection.projective
#print axioms ECIdentity.TernaryProjection.projective_inverse
#print axioms ECIdentity.TernaryProjection.affine_chart
#print axioms ECIdentity.TernaryProjection.projection_iff
#print axioms ECIdentity.TernaryProjection.monic_scale
#print axioms ECIdentity.TernaryProjection.monic_iff
#print axioms ECIdentity.TernaryProjection.back_then_forward
#print axioms ECIdentity.TernaryProjection.forward_then_back
#print axioms ECIdentity.TernaryProjection.forward_iff
#print axioms ECIdentity.TernaryProjection.reconstruct_monic
#print axioms ECIdentity.TernaryProjection.denominator_ell
#print axioms ECIdentity.TernaryProjection.denominator_exception
#print axioms ECIdentity.TernaryProjection.ell_exception
#print axioms ECIdentity.TernaryProjection.interpolate_zero
#print axioms ECIdentity.TernaryProjection.interpolate_one
#print axioms ECIdentity.TernaryProjection.coeff_endpoints
#print axioms ECIdentity.TernaryProjection.delta_factorization
#print axioms ECIdentity.TernaryProjection.delta_factor_zero
#print axioms ECIdentity.TernaryProjection.start_regular
#print axioms ECIdentity.TernaryProjection.start_initial
#print axioms ECIdentity.TernaryProjection.target_initial
#print axioms ECIdentity.TernaryProjection.nodal_model
#print axioms ECIdentity.TernaryProjection.nodal_translation
#print axioms ECIdentity.TernaryProjection.op_add
#print axioms ECIdentity.TernaryProjection.op_sub
#print axioms ECIdentity.TernaryProjection.defect_zero
#print axioms ECIdentity.TernaryProjection.elimination_identity
#print axioms ECIdentity.TernaryProjection.eliminate_iff
#print axioms ECIdentity.TernaryProjection.reconstruct_row
#print axioms ECIdentity.TernaryProjection.Rows.forward
#print axioms ECIdentity.TernaryProjection.Rows.backward
#print axioms ECIdentity.TernaryProjection.Rows.up_down
#print axioms ECIdentity.TernaryProjection.Rows.down_up
#print axioms ECIdentity.TernaryProjection.Rows.recoverA_eq
#print axioms ECIdentity.TernaryProjection.Rows.reduceEquiv
#print axioms ECIdentity.TernaryProjection.Rows.lastEquiv
#print axioms ECIdentity.TernaryProjection.Rows.parametrization
#print axioms ECIdentity.TernaryProjection.start_rows
#print axioms ECIdentity.TernaryProjection.target_rows
#print axioms ECIdentity.TernaryProjection.reconstruct_rows
#print axioms ECIdentity.TernaryProjection.Depth.one
#print axioms ECIdentity.TernaryProjection.Depth.add
#print axioms ECIdentity.TernaryProjection.Depth.sub
#print axioms ECIdentity.TernaryProjection.Depth.mul
#print axioms ECIdentity.TernaryProjection.Depth.div
#print axioms ECIdentity.TernaryProjection.Depth.pow
#print axioms ECIdentity.TernaryProjection.Depth.map
#print axioms ECIdentity.TernaryProjection.Depth.peel
#print axioms ECIdentity.TernaryProjection.Depth.lower
#print axioms ECIdentity.TernaryProjection.Depth.finite
#print axioms ECIdentity.TernaryProjection.Depth.interpolated
#print axioms ECIdentity.TernaryProjection.Rows.starting_depth
#print axioms ECIdentity.TernaryProjection.Rows.pivot_at_depth
#print axioms ECIdentity.TernaryProjection.Rows.pivot_unique
#print axioms ECIdentity.TernaryProjection.Selection.fiber_degree
#print axioms ECIdentity.TernaryProjection.Selection.square_degree
#print axioms ECIdentity.TernaryProjection.Selection.roots_card
#print axioms ECIdentity.TernaryProjection.Selection.square_fiber_bound
#print axioms ECIdentity.TernaryProjection.Selection.cube_fiber_bound
#print axioms ECIdentity.TernaryProjection.Selection.square_mem
#print axioms ECIdentity.TernaryProjection.Selection.geometric_succ
#print axioms ECIdentity.TernaryProjection.Selection.bad_bound
#print axioms ECIdentity.TernaryProjection.Selection.squarePreimage_card
#print axioms ECIdentity.TernaryProjection.Selection.excluded_bound
#print axioms ECIdentity.TernaryProjection.Selection.allowed
#print axioms ECIdentity.TernaryProjection.Selection.root_cube
#print axioms ECIdentity.TernaryProjection.Selection.root_ne
#print axioms ECIdentity.TernaryProjection.Selection.fiber_mem
#print axioms ECIdentity.TernaryProjection.Selection.Regular.length
#print axioms ECIdentity.TernaryProjection.Selection.Regular.append
#print axioms ECIdentity.TernaryProjection.Selection.budget_mono
#print axioms ECIdentity.TernaryProjection.Selection.select_list
#print axioms ECIdentity.TernaryProjection.Selection.as_vector
#print axioms ECIdentity.TernaryProjection.Selection.select_vector
#print axioms ECIdentity.TernaryProjection.Specializes.denom
#print axioms ECIdentity.TernaryProjection.Specializes.evaluation
#print axioms ECIdentity.TernaryProjection.Specializes.unique
#print axioms ECIdentity.TernaryProjection.Specializes.nonzero
#print axioms ECIdentity.TernaryProjection.Specializes.constant
#print axioms ECIdentity.TernaryProjection.Specializes.variable_at
#print axioms ECIdentity.TernaryProjection.Specializes.zero
#print axioms ECIdentity.TernaryProjection.Specializes.one
#print axioms ECIdentity.TernaryProjection.Specializes.add
#print axioms ECIdentity.TernaryProjection.Specializes.neg
#print axioms ECIdentity.TernaryProjection.Specializes.sub
#print axioms ECIdentity.TernaryProjection.Specializes.mul
#print axioms ECIdentity.TernaryProjection.Specializes.pow
#print axioms ECIdentity.TernaryProjection.Specializes.inv
#print axioms ECIdentity.TernaryProjection.Specializes.div
#print axioms ECIdentity.TernaryProjection.Specializes.interpolated
#print axioms ECIdentity.TernaryProjection.Specializes.of_cube
#print axioms ECIdentity.TernaryProjection.Rows.UnitChain.reducible
#print axioms ECIdentity.TernaryProjection.Rows.unit_chain
#print axioms ECIdentity.TernaryProjection.rational_rows_at
#print axioms ECIdentity.TernaryProjection.rational_rows_zero
#print axioms ECIdentity.TernaryProjection.rational_rows_one
#print axioms ECIdentity.TernaryProjection.rational_parametrization
#print axioms ECIdentity.TernaryProjection.gamma_degree
#print axioms ECIdentity.TernaryProjection.gamma_not_cube
#print axioms ECIdentity.TernaryProjection.gamma_at
#print axioms ECIdentity.TernaryProjection.moving_zero
#print axioms ECIdentity.TernaryProjection.moving_one
#print axioms ECIdentity.TernaryProjection.simultaneous_algebra
#print axioms ECIdentity.TernaryProjection.movingC_at
#print axioms ECIdentity.TernaryProjection.movingC_zero
#print axioms ECIdentity.TernaryProjection.movingC_one
#print axioms ECIdentity.TernaryProjection.simple_delta
#print axioms ECIdentity.TernaryProjection.specializes_coord
#print axioms ECIdentity.TernaryProjection.endpoint_coordinates
#print axioms ECIdentity.TernaryProjection.rational_point
#print axioms ECIdentity.TernaryProjection.node_regular
#print axioms ECIdentity.TernaryProjection.node_coordinates
#print axioms ECIdentity.TernaryProjection.node_separated
#print axioms ECIdentity.TernaryProjection.ordinate_regular
