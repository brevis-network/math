import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A projective quadratic over a finite binary field

Every common row of two invertible bilinear graphs is a root of a homogeneous
binary quadratic. When its middle coefficient is nonzero, an affine change
of variable reduces the root count to an Artin–Schreier fibre. A zero
middle coefficient gives one root unless the entire form vanishes.
The counts take values in an independent semiring.
-/

namespace BinarySecant.Match

open Finset

variable {K : Type*} [Field K] [CharP K 2]
variable {S : Type*} [Semiring S]

/-- The coefficient of the square term is the value at infinity. -/
def quad (a b c : K) : Option K → K
  | none => a
  | some x => a*x^2+b*x+c

variable [Fintype K] [DecidableEq K]

/-- Count the elements of a single Artin–Schreier fibre. -/
def artin (S : Type*) [Semiring S] (v : K) : S :=
  ∑ x : K, if x^2+x = v then 1 else 0

theorem artin_two {v : K} (hz : ∃ z : K, z^2+z = v) :
    artin S v = 2 := by
  obtain ⟨z,rfl⟩ := hz
  have h (x : K) : x^2+x=z^2+z ↔ x=z ∨ x=z+1 := by
    rw [← CharTwo.add_eq_zero, ← CharTwo.add_eq_zero (a := x) (b := z),
      ← CharTwo.add_eq_zero (a := x) (b := z+1), ← mul_eq_zero]
    grind
  have hs : univ.filter (fun x : K => x^2+x=z^2+z) = {z,z+1} := by
    ext x
    simp [h]
  rw [artin,sum_boole,hs,card_pair (by simp)]
  simp

omit [CharP K 2] in
theorem artin_zero {v : K} (hz : ¬ ∃ z : K, z^2+z = v) :
    artin S v = 0 := by
  have h (z : K) : z^2+z ≠ v := fun he => hz ⟨z,he⟩
  simp [artin,h]

/-- The baseline count, before the correction for two equal graphs. -/
def baseline (S : Type*) [Semiring S] (b v : K) : S :=
  if b = 0 then 1 else artin S (v/b^2)

omit [Fintype K] [DecidableEq K] in
theorem artin_change {a b c t v : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : a*c + t*(b+t) = v) (x : K) :
    ((a*x+t)/b)^2+(a*x+t)/b = v/b^2 ↔ quad a b c (some x) = 0 := by
  rw [div_pow, ← mul_div_mul_right (a*x+t) b hb, ← sq, ← add_div,
    div_left_inj' (pow_ne_zero 2 hb), ← CharTwo.add_eq_zero, ← hv, quad]
  rw [show (a*x+t)^2+(a*x+t)*b+(a*c+t*(b+t)) =
      a * (a*x^2+b*x+c) by grind]
  exact mul_eq_zero.trans (or_iff_right ha)

theorem quad_nonsingular {a b c t v : K} (hb : b ≠ 0)
    (hv : a*c + t*(b+t) = v) :
    (∑ x : Option K, if quad a b c x = 0 then (1:S) else 0) =
      baseline S b v := by
  rw [baseline,if_neg hb,Fintype.sum_option]
  by_cases ha : a = 0
  · subst a
    have he : ∃ z : K, z^2+z = v/b^2 := by
      refine ⟨t/b,?_⟩
      rw [← hv,zero_mul,zero_add]
      field_simp
      ring
    have hl (x : K) : quad 0 b c (some x) = 0 ↔ x = c/b := by
      rw [quad,zero_mul,zero_add,CharTwo.add_eq_zero,eq_div_iff hb,mul_comm]
    simp [artin_two he,hl,show quad 0 b c none = 0 by rfl,one_add_one_eq_two]
  · let e := ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight t)).trans
      (Equiv.mulRight₀ b⁻¹ (inv_ne_zero hb))
    rw [show quad a b c none = a by rfl,if_neg ha,zero_add,artin]
    apply Fintype.sum_equiv e
    intro x
    have hex : e x = (a*x+t)/b := by rw [div_eq_mul_inv]; rfl
    simp only [hex,artin_change ha hb hv]

theorem quad_singular (a c : K) :
    (∑ x : Option K, if quad a 0 c x = 0 then (1:S) else 0) =
      1 + if a = 0 ∧ c = 0 then (Fintype.card K:S) else 0 := by
  rw [Fintype.sum_option]
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0 <;> simp [quad,hc]
  · have h : Function.Surjective (fun x : K => x^2) :=
      Finite.injective_iff_surjective.mp CharTwo.sq_injective
    obtain ⟨y,hy⟩ := h (c/a)
    have hl (x : K) : quad a 0 c (some x) = 0 ↔ x = y := by
      rw [quad,zero_mul,add_zero,CharTwo.add_eq_zero,mul_comm,
        ← eq_div_iff ha,← hy]
      exact CharTwo.sq_injective.eq_iff
    simp [hl, show quad a 0 c none = a by rfl,ha]

/-- Count all projective roots. An identically zero form adds one
copy of the field cardinality to the baseline. -/
theorem quad_count {a b c t v : K} (hv : a*c + t*(b+t) = v) :
    (∑ x : Option K, if quad a b c x = 0 then (1:S) else 0) =
    baseline S b v + if a = 0 ∧ b = 0 ∧ c = 0 then (Fintype.card K:S) else 0 := by
  by_cases hb : b = 0
  · subst b
    rw [quad_singular]
    simp [baseline]
  · simp [quad_nonsingular hb hv,hb]

end BinarySecant.Match

