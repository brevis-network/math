import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational plane forms on the Frobenius graph

An affine point is `some x`; the point at infinity is `none`.
The stored multiplicities use only field arithmetic and equality.
The polynomial realization will certify the multiplicity formula.
-/

namespace BinaryCircle.Plane

open Polynomial

/-- The fixed bilinear form has coefficients `e,t,t^q,f`. -/
structure Form (q : ℕ) (K : Type*) [Field K] where
  e : K
  t : K
  f : K
  e_fixed : e^q = e
  f_fixed : f^q = f
  nz : e ≠ 0 ∨ t ≠ 0 ∨ f ≠ 0

variable {q : ℕ} {K F : Type*} [Field K] [Field F]

/-- Direction of a two-component nonzero vector. -/
def direction [DecidableEq K] (w : K × K) : Option K :=
  if w.2 = 0 then none else some (w.1/w.2)

/-- Rational projective combinations of two vectors. -/
def combine (ι : F →+* K) (u v : K × K) : Option F → K × K
  | none => u
  | some a => (ι a*u.1+v.1,ι a*u.2+v.2)

theorem pow_twice [Fintype K] (hK : Fintype.card K = q^2) (x : K) :
    (x^q)^q = x := by
  rw [← pow_mul,← sq,← hK,FiniteField.pow_card]

theorem add_pow {A : Type*} [CommSemiring A] [CharP A 2]
    (hp : ∃ n : ℕ, q = 2^n) (x y : A) : (x+y)^q = x^q+y^q := by
  obtain ⟨n,rfl⟩ := hp
  exact add_pow_char_pow _ _ _ _

namespace Form

variable (B : Form q K)

def disc : K := B.e * B.f + B.t^(q+1)

def eval : Option K → K
  | none => B.e
  | some x => B.e*x^(q+1) + B.t*x + B.t^q*x^q + B.f

def mult [DecidableEq K] (x : Option K) : ℕ :=
  if B.eval x = 0 then (if B.disc = 0 then q+1 else 1) else 0

noncomputable def poly : K[X] :=
  C B.e * X^(q+1) + (C B.t * X + C (B.t^q) * X^q + C B.f)

theorem eval_poly (x : K) : B.poly.eval x = B.eval (some x) := by
  simp only [poly,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval]
  ring

theorem simple [DecidableEq K] (h : B.disc ≠ 0) (x : Option K) :
    B.mult x = if B.eval x = 0 then 1 else 0 := by
  simp [mult,h]

theorem positive [DecidableEq K] (x : Option K) :
    0 < B.mult x ↔ B.eval x = 0 := by
  unfold mult
  split_ifs <;> simp_all

theorem degree_full (hq : 1 < q) (he : B.e ≠ 0) : B.poly.natDegree = q+1 := by
  have h₁ : (C B.t * X).natDegree ≤ q :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; exact hq.le)
  have h₂ : (C (B.t^q) * X^q).natDegree ≤ q :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  have h₃ : (C B.t * X + C (B.t^q)*X^q + C B.f).natDegree ≤ q :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h₁ h₂))
      (by rw [natDegree_C]; omega))
  rw [poly,natDegree_add_eq_left_of_natDegree_lt (by
    rw [natDegree_C_mul_X_pow _ _ he]
    exact Nat.lt_succ_of_le h₃),natDegree_C_mul_X_pow _ _ he]

theorem degree_trace (hq : 1 < q) (he : B.e = 0) (ht : B.t ≠ 0) :
    B.poly.natDegree = q := by
  have h₂ := natDegree_C_mul_X_pow q _ (pow_ne_zero q ht)
  have h₁ : (C B.t * X + C (B.t^q) * X^q).natDegree = q := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by
      rw [natDegree_C_mul_X _ ht,h₂]; exact hq),h₂]
  rw [poly,he,map_zero,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_C,h₁]; omega),h₁]

theorem poly_constant (he : B.e = 0) (ht : B.t = 0) (hq : 1 < q) :
    B.poly = C B.f := by
  simp [poly,he,ht,zero_pow (show q ≠ 0 by omega)]

theorem poly_ne_zero (hq : 1 < q) : B.poly ≠ 0 := by
  by_cases he : B.e = 0
  · by_cases ht : B.t = 0
    · have hf := B.nz.resolve_left (not_not.mpr he) |>.resolve_left (not_not.mpr ht)
      rw [B.poly_constant he ht hq]
      exact C_ne_zero.mpr hf
    · intro h
      have hd := B.degree_trace hq he ht
      rw [h,natDegree_zero] at hd
      omega
  · intro h
    have hd := B.degree_full hq he
    rw [h,natDegree_zero] at hd
    omega

end Form

end BinaryCircle.Plane
