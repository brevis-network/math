import BinaryCircle.JetSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.CharP.Algebra

/-!
# The local expansion at infinity on the ordinary model

Put T = x/y and v = 1/x. Write v = T² S. The Weierstrass equation
determines S recursively, with constant coefficient 1. The translated
secant slope has the form 1/T + T ρ. Both S and ρ are constructed as
actual power series and supply the four jet coefficients.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open PowerSeries BinaryHecke.Model

variable {K : Type*} [Field K]

private def step (A c : K) (S : PowerSeries K) : PowerSeries K :=
  1 + X*S + X^2*(C A*S) + X^6*(C (c^2)*S^3)

private theorem step_diff (A c : K) {S U : PowerSeries K} {n : ℕ} (h : X^n ∣ S-U) :
    X^(n+1) ∣ step A c S - step A c U := by
  obtain ⟨w,hw⟩ := h
  have he : step A c S - step A c U =
      X*(S-U)*(1 + X*C A + X^5*C (c^2)*(S^2+S*U+U^2)) := by
    unfold step
    ring
  rw [he,hw,← mul_assoc,← pow_succ']
  exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)

private theorem stable (A c : K) (i j : ℕ) :
    (X : PowerSeries K)^i ∣ (step A c)^[i] 0 - (step A c)^[i+j] 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact step_diff A c ih

/-- S is computed coefficient by coefficient by iteration. -/
def S (A c : K) : PowerSeries K :=
  PowerSeries.mk fun i => coeff i ((step A c)^[i+1] 0)

private theorem agree (A c : K) (n : ℕ) :
    X^n ∣ S A c - (step A c)^[n] 0 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,S,coeff_mk]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (map_sub _ _ _).symm.trans (X_pow_dvd_iff.mp (stable A c (i+1) j) i (by omega))

theorem S_eq (A c : K) :
    S A c = 1 + X*S A c + X^2*(C A*S A c) + X^6*(C (c^2)*S A c^3) := by
  change S A c = step A c (S A c)
  ext n
  have h := X_pow_dvd_iff.mp (step_diff A c (agree A c n)) n (by omega)
  rw [map_sub,sub_eq_zero,← Function.iterate_succ_apply' (step A c) n 0] at h
  rw [h,S,coeff_mk]

theorem S_coeff (A c : K) :
    coeff 0 (S A c) = 1 ∧ coeff 1 (S A c) = 1 ∧ coeff 2 (S A c) = 1+A := by
  have h0 : coeff 0 (S A c) = 1 := by rw [S_eq]; simp
  have h1 : coeff 1 (S A c) = 1 := by
    rw [S_eq]
    norm_num [coeff_succ_X_mul,coeff_X_pow_mul',h0]
  have h2 : coeff 2 (S A c) = 1+A := by
    rw [S_eq]
    norm_num [coeff_succ_X_mul,coeff_X_pow_mul',coeff_C_mul,h0,h1]
  exact ⟨h0,h1,h2⟩

def inverseX (A c : K) : PowerSeries K := X^2 * S A c

theorem inverseX_ne (A c : K) : inverseX A c ≠ 0 := by
  intro h
  have hz := congrArg (coeff 2) h
  rw [inverseX,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,(S_coeff A c).1,map_zero] at hz
  exact one_ne_zero hz

@[simp] theorem inverseX_constant (A c : K) : constantCoeff (inverseX A c) = 0 := by
  simp [inverseX]

def rho (A c z w : K) : PowerSeries K :=
  (C z + X*C w) * S A c * (1+C z*inverseX A c)⁻¹

theorem rho_eq (A c z w : K) :
    rho A c z w * (1+C z*inverseX A c) = (C z + X*C w) * S A c := by
  rw [rho,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]

def translatedX (A c z w : K) : PowerSeries K :=
  let r := rho A c z w
  C z + X*r + X^2*r^2 + X^4*(C (c^2)*S A c^2)

variable [CharP K 2]

theorem rho_coeff (A c z w : K) :
    coeff 0 (rho A c z w) = z ∧ coeff 1 (rho A c z w) = z+w ∧
    coeff 2 (rho A c z w) = z*(1+A)+w+z^2 := by
  have h (n : ℕ) := congrArg (coeff n) (rho_eq A c z w)
  obtain ⟨s0,s1,s2⟩ := S_coeff A c
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [inverseX,Covers.coeff_product,map_add] at h0 h1 h2
  norm_num [Finset.sum_range_succ,coeff_X,coeff_X_pow,coeff_C,coeff_one,s0,s1,s2] at h0 h1 h2
  simp only [← coeff_zero_eq_constantCoeff_apply] at h0 h1 h2
  grind

theorem translatedX_coeff (A c z w : K) :
    coeff 0 (translatedX A c z w) = z ∧ coeff 1 (translatedX A c z w) = z ∧
    coeff 2 (translatedX A c z w) = z^2+z+w ∧
    coeff 3 (translatedX A c z w) = z^2+z+w+A*z := by
  obtain ⟨h0,h1,h2⟩ := rho_coeff A c z w
  simp only [translatedX,map_add,coeff_X_pow_mul',coeff_succ_X_mul,coeff_zero_X_mul]
  norm_num [sq,Covers.coeff_product,Finset.sum_range_succ,coeff_C,h0,h1,h2]
  grind

variable {k : Type*} [Field k] [Algebra k K] {A c : k}

def horizontal : Point K A c → PowerSeries K × PowerSeries K
  | .zero => (1,inverseX (algebraMap k K A) (algebraMap k K c))
  | .some z w _ => (translatedX (algebraMap k K A) (algebraMap k K c) z w,1)

/-- The actual local projection has exactly the jet used by the matrix. -/
theorem coord (P : Point K A c) : (Jet.horizontal P).Coord (horizontal P) := by
  cases P with
  | zero =>
    obtain ⟨h0,h1,_⟩ := S_coeff (algebraMap k K A) (algebraMap k K c)
    constructor <;>
      norm_num [Jet.pairCoeff,Jet.horizontal,horizontal,inverseX,coeff_one,coeff_X_pow_mul',
        ← coeff_zero_eq_constantCoeff_apply,h0,h1]
  | some z w h =>
    obtain ⟨h0,h1,h2,h3⟩ := translatedX_coeff (algebraMap k K A) (algebraMap k K c) z w
    constructor <;>
      norm_num [Jet.pairCoeff,Jet.horizontal,horizontal,coeff_one,← coeff_zero_eq_constantCoeff_apply,
        h0,h1,h2,h3]

def project (M : Mobius K) (U : PowerSeries K × PowerSeries K) :
    PowerSeries K × PowerSeries K :=
  (C M.a * U.1 + C M.b * U.2, C M.c * U.1 + C M.d * U.2)

omit [CharP K 2] in
theorem project_coord (M : Mobius K) {J : Jet K} {U : PowerSeries K × PowerSeries K}
    (h : J.Coord U) : (J.move M).Coord (project M U) := by
  have he (n : ℕ) : Jet.pairCoeff n (project M U) = M.apply (Jet.pairCoeff n U) := by
    simp [Jet.pairCoeff,project,Mobius.apply,coeff_C_mul]
  constructor <;> simp only [he,Jet.move,h.zero,h.one,h.two,h.three]

end BinaryCircle.Plane.Local

end
