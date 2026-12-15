import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Local lemmas in the deterministic pair sampler and product count.
The prime estimates, elliptic group operations and the oscillatory integral
estimates are not formalized here. -/
namespace ECIdentity.PairSampling

section Finite
open Finset

/-- The raw second moment of a pairwise independent count. -/
theorem rawMoment {ι Ω : Type*} (I : Finset ι) (S : Finset Ω)
    (Y : ι → Ω → ℝ) (p : ℝ) [DecidableEq ι]
    (pair : ∀ i ∈ I, ∀ j ∈ I, ∑ ω ∈ S, Y i ω * Y j ω =
       S.card * p^2 + if i=j then (S.card:ℝ)*(p-p^2) else 0)
    :
    ∑ ω ∈ S, (∑ i ∈ I, Y i ω)^2 =
      (S.card:ℝ)*((I.card:ℝ)*p)^2 + (S.card:ℝ)*I.card*(p-p^2) := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  have h (i : ι) (hi : i ∈ I) :
      ∑ ω ∈ S, ∑ j ∈ I, Y i ω * Y j ω =
       (I.card:ℝ)*S.card*(p*p) + S.card*(p-p*p) := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun j hj => pair i hi j hj) ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq_of_mem I i _ hi]
    ring
  rw [sum_congr (s₂ := I) rfl h, sum_const, nsmul_eq_mul]
  ring

/-- The variance suffices even if some seeds never hit. -/
theorem countMisses {Ω : Type*} (S M : Finset Ω) (z : Ω → ℝ) (u : ℝ)
    (positive : 0 < u) (subset : M ⊆ S)
    (zero : ∀ x ∈ M, z x = 0)
    (variance : ∑ x ∈ S, (z x-u)^2 ≤ S.card*u) :
    (M.card:ℝ)*u ≤ S.card := by
  apply le_of_mul_le_mul_right _ positive
  calc
    _ = ∑ _x ∈ M, u^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ = ∑ x ∈ M, (z x-u)^2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [zero i hi]
      ring
    _ ≤ ∑ x ∈ S, (z x-u)^2 :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := variance

theorem centeredMoment {Ω : Type*} (S : Finset Ω) (z : Ω → ℝ) (u p : ℝ)
    (linear : ∑ x ∈ S, z x = S.card*u)
    (squares : ∑ x ∈ S, (z x)^2 = S.card*u^2 + S.card*u*(1-p)) :
    ∑ x ∈ S, (z x-u)^2 = S.card*u*(1-p) := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
           ← sum_mul, ← mul_sum, squares, linear]
  ring
end Finite

section Arithmetic
theorem divisorBudget (D M N R : ℕ) (hN : 0 < N) (hd : D ∣ N) (hm : M ∣ N)
    (hg : D.gcd M ≤ R) : D*M ≤ R*N := by
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul hg (Nat.le_of_dvd hN (Nat.lcm_dvd hd hm))

theorem differenceRatio (a b h b' h' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    h/(a*b)-h'/(a*b')=(h*b'-h'*b)/(a*b*b') := by
  field_simp

theorem blockBound (a b t e : ℝ)
    (ha : 1/2-2*t ≤ a) (hb : 1/8-t ≤ b)
    (he : e ≤ t) : 1-(a+b)+e ≤ 3/8+4*t := by linarith

theorem constantBound :
    12*((3:ℝ)/8+4/1000) < (214/100:ℝ)^2 ∧
    12*((3:ℝ)/8) = 9/2 := by constructor <;> norm_num

/- Exponents for the three terms after summing the frequencies in one band.
The variable v includes the small characteristic when needed. -/
theorem diagonalBound (a b h v t : ℝ)
    (ha : a ≤ 1/2-t) (hv : v ≤ t/100)
    (hh : h ≤ a+b-1/2+v+t/100) : (h-b)/2 ≤ -(49/100)*t := by linarith

theorem derivativeBound (a b h v t : ℝ)
    (ha : a ≤ 1/2-t) (hb : b ≤ 1/8) (hv : v ≤ t/100)
    (hh : h ≤ a+b-1/2+v+t/100) :
    h+(1-v-a-b+h)/4-a/2 ≤ -(191/400)*t := by linarith

theorem reciprocalBound (a b h v t : ℝ)
    (ha : a ≤ 1/2-t) (hb : b ≤ 1/8) (hv : v ≤ t/100)
    (hh : h ≤ a+b-1/2+v+t/100) :
    h-(1-v-a-b+h)/4 ≤ -(393/400)*t := by linarith
end Arithmetic

#print axioms rawMoment
#print axioms countMisses
#print axioms centeredMoment
#print axioms divisorBudget
#print axioms differenceRatio
#print axioms blockBound
#print axioms constantBound
#print axioms diagonalBound
#print axioms derivativeBound
#print axioms reciprocalBound
end ECIdentity.PairSampling
