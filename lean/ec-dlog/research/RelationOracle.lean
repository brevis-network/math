import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Components of the short relation reduction.
The midpoint must lie in the original group fiber, even with 2-torsion. -/

namespace ECIdentity.RelationOracle

section Midpoint
variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

theorem lattice_midpoint (f : A →+ G) (x y z : A) (T : G)
    (hx : f x = T) (hz : f z = 0) (hy : y = x+(z+z)) :
    f (x+z) = T ∧ (x+z)+(x+z) = x+y := by
  constructor
  · rw [map_add, hx, hz, add_zero]
  · rw [hy]
    abel

theorem interval_midpoint {a b x y z : ℤ} (hx : a ≤ x ∧ x < b)
    (hy : a ≤ y ∧ y < b) (hz : z+z=x+y) :
    a ≤ z ∧ z < b := by omega

theorem square_midpoint (x y z : ℤ) (hz : z+z=x+y) :
    4*z^2+(x-y)^2=2*x^2+2*y^2 := by
  linear_combination (2*z+x+y)*hz

theorem ball_midpoint {I : Type*} (S : Finset I) (x y z : I → ℤ) (J : ℤ)
    (mid : ∀ i ∈ S, z i+z i=x i+y i)
    (hx : ∑ i ∈ S, (x i)^2=J) (hy : ∑ i ∈ S, (y i)^2=J)
    (hne : ∃ i ∈ S, x i ≠ y i) : ∑ i ∈ S, (z i)^2 < J := by
  have pos : 0 < ∑ i ∈ S, (x i-y i)^2 := by
    apply Finset.sum_pos'
    · intro i _
      exact sq_nonneg _
    · obtain ⟨i,hi,h⟩ := hne
      exact ⟨i,hi,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩
  have h := Finset.sum_congr (s₁ := S) rfl
    (fun i hi => square_midpoint (x i) (y i) (z i) (mid i hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hx, hy] at h
  linarith

end Midpoint

section Quotient
variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

theorem linear_solution (f : A →+ G) (P Q : G) (v w : A) (a b j : ℕ)
    (hv : f v = a • P) (hw : f w = Q - b • P) :
    (b+a*j) • P = Q ↔ f (j • v - w) = 0 := by
  rw [map_sub, map_nsmul, hv, hw, sub_eq_zero, add_smul, Nat.mul_comm a j,
    mul_smul, eq_sub_iff_add_eq, add_comm]

theorem first_solution (a b j : ℕ) (P Q : G)
    (hit : (b+a*j) • P=Q)
    (all : ∀ i : ℕ, i • P=Q → ∃ k, i=b+a*k ∧ j ≤ k) :
    (b+a*j) • P = Q ∧ ∀ i : ℕ, i • P=Q → b+a*j≤i := by
  refine ⟨hit,?_⟩
  intro i hi
  obtain ⟨k,rfl,hjk⟩ := all i hi
  exact Nat.add_le_add_left (Nat.mul_le_mul_left a hjk) _

theorem residual_interval (a b k : ℕ) (hb : b < a) :
    (b+a*k)%a=b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

end Quotient

#print axioms lattice_midpoint
#print axioms interval_midpoint
#print axioms square_midpoint
#print axioms ball_midpoint
#print axioms linear_solution
#print axioms first_solution
#print axioms residual_interval

end ECIdentity.RelationOracle
