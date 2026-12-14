import BinaryCircle.FourRows
import Mathlib.Tactic.IntervalCases

/-!
# Norm of a section of the degree-four system

Multiplying by the pullback under negation eliminates the ordinate.
The resulting degree at most four polynomial counts the finite zeros,
and every missing degree accounts for one vanishing order at the origin.
-/

namespace BinaryCircle.Plane.Quartic

open Polynomial BinaryHecke.Model

noncomputable section

variable {K : Type*} [Field K]

def norm (a c : K) (B : Raw K) : K[X] :=
  C (B.e^2) * X^4 + C (B.e*B.t+B.t^2) * X^3 +
  C (B.u^2+B.t*B.u+B.t^2*a) * X^2 + C (B.t*B.f) * X + C (B.f^2+B.t^2*c^2)

def constant (a c : K) (B : Raw K) (z : K) :=
  B.e^2*z^4 + (B.e*B.t+B.t^2)*z^3 +
  (B.u^2+B.t*B.u+B.t^2*a)*z^2 + B.t*B.f*z + (B.f^2+B.t^2*c^2)

def linear (B : Raw K) (z : K) := (B.e*B.t+B.t^2)*z^2+B.t*B.f

def quadratic (a : K) (B : Raw K) (z : K) :=
  (B.e*B.t+B.t^2)*z+(B.u^2+B.t*B.u+B.t^2*a)

def cubic (B : Raw K) := B.e*B.t+B.t^2

theorem norm_coeff (a c : K) (B : Raw K) (n : ℕ) :
    (norm a c B).coeff n =
      B.e^2*(if n=4 then 1 else 0) + (B.e*B.t+B.t^2)*(if n=3 then 1 else 0) +
      (B.u^2+B.t*B.u+B.t^2*a)*(if n=2 then 1 else 0) +
      (B.t*B.f)*(if 1=n then 1 else 0) + (if n=0 then B.f^2+B.t^2*c^2 else 0) := by
  simp only [norm,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem norm_ne (a c : K) (B : Raw K) (hB : B.Nonzero) : norm a c B ≠ 0 := by
  intro h
  have he : B.e = 0 := by
    have he := congrArg (fun f : K[X] => f.coeff 4) h
    simpa [norm_coeff] using he
  have ht : B.t = 0 := by
    have ht := congrArg (fun f : K[X] => f.coeff 3) h
    simpa [norm_coeff,he] using ht
  have hu : B.u = 0 := by
    have hu := congrArg (fun f : K[X] => f.coeff 2) h
    simpa [norm_coeff,he,ht] using hu
  have hf : B.f = 0 := by simpa [norm,he,ht,hu] using h
  simp [Raw.Nonzero,he,ht,hu,hf] at hB

theorem infinity {k : Type*} [Field k] [Algebra k K] {A D : k}
    (a c : K) (B : Raw K) {n : ℕ} (hn : n ≤ 4)
    (hv : ∀ j, j < n → hit B (quartic (0 : Point K A D) j) = 0) :
    (norm a c B).natDegree + n ≤ 4 := by
  have he : 0 < n → B.e = 0 := by
    intro h
    simpa [hit,show (0 : Point K A D) = .zero from rfl,quartic] using hv 0 h
  have ht : 1 < n → B.t = 0 := by
    intro h
    simpa [hit,show (0 : Point K A D) = .zero from rfl,quartic] using hv 1 h
  have hu : 2 < n → B.u = 0 := by
    intro h
    simpa [hit,show (0 : Point K A D) = .zero from rfl,quartic,ht (by omega)] using hv 2 h
  rw [← Nat.le_sub_iff_add_le hn,natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [norm_coeff]
  grind

variable [CharP K 2]

theorem shift (a c : K) (B : Raw K) (z : K) :
    norm a c B = C (B.e^2) * (X-C z)^4 + C (cubic B) * (X-C z)^3 +
      C (quadratic a B z) * (X-C z)^2 + C (linear B z) * (X-C z) + C (constant a c B z) := by
  simp only [norm,cubic,quadratic,linear,constant,map_pow,map_mul,map_add]
  grind

theorem multiplicity (a c : K) (B : Raw K) (z : K) (hB : B.Nonzero)
    {n : ℕ} (hn : n ≤ 4)
    (h₀ : 0 < n → constant a c B z = 0)
    (h₁ : 1 < n → linear B z = 0)
    (h₂ : 2 < n → quadratic a B z = 0)
    (h₃ : 3 < n → cubic B = 0) :
    n ≤ (norm a c B).rootMultiplicity z := by
  rw [le_rootMultiplicity_iff (norm_ne a c B hB),shift a c B z]
  interval_cases n
  · simp
  · rw [h₀ (by decide),map_zero,add_zero]
    refine ⟨C (B.e^2) * (X-C z)^3 + C (cubic B) * (X-C z)^2 +
      C (quadratic a B z) * (X-C z) + C (linear B z), by ring⟩
  · rw [h₀ (by decide),h₁ (by decide),map_zero,add_zero,zero_mul,add_zero]
    refine ⟨C (B.e^2) * (X-C z)^2 + C (cubic B) * (X-C z) +
      C (quadratic a B z), by ring⟩
  · rw [h₀ (by decide),h₁ (by decide),h₂ (by decide),map_zero]
    refine ⟨C (B.e^2) * (X-C z) + C (cubic B), by ring⟩
  · rw [h₀ (by decide),h₁ (by decide),h₂ (by decide),h₃ (by decide),map_zero]
    exact ⟨C (B.e^2), by ring⟩

end

end BinaryCircle.Plane.Quartic
