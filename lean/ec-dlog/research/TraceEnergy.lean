import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Energy and precision for trace-difference.md and integer-moments.md.
The local coefficient estimate uses actual polynomials over any
commutative ring with a nilpotent ideal.
-/
namespace ECIdentity.TraceEnergy

open Finset

variable {ι κ : Type*}

theorem column (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℤ)) f

theorem aggregate (s : Finset ι) (t : Finset κ) (v : ι → κ → ℤ) :
    (∑ j ∈ t, (∑ i ∈ s, v i j)^2) ≤
      (s.card : ℤ) * ∑ i ∈ s, ∑ j ∈ t, (v i j)^2 := by
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => column s (fun i => v i j))

def common (E U p : ℤ) := (2*E-(p-1)*U)/(2*p)

theorem energy_bound (s : Finset ι) (t : Finset κ) (v : ι → κ → ℤ)
    (E U Et p : ℤ) (hp : p = s.card)
    (total_eq : 2*E+U = ∑ j ∈ t, (∑ i ∈ s, v i j)^2)
    (local_eq : 2*Et+U = ∑ i ∈ s, ∑ j ∈ t, (v i j)^2) :
    2*E-(p-1)*U ≤ 2*p*Et := by
  have h := aggregate s t v
  rw [← total_eq, ← local_eq, ← hp] at h
  linarith

theorem common_le {E U Et p : ℤ} (hp : 0 < p)
    (he : 2*E-(p-1)*U ≤ 2*p*Et) :
    common E U p ≤ Et := by
  have h := Int.ediv_mul_le (2*E-(p-1)*U) (show 2*p ≠ 0 by omega)
  unfold common
  apply le_of_mul_le_mul_left _ (show 0 < 2*p by omega)
  linarith

theorem threshold {E U p B P : ℤ} (hp : 0 < p) (hb : common E U p - P ≤ B) :
    2*E-(p-1)*U < 2*p*(B+P+1) := by
  unfold common at hb
  have h₁ := Int.lt_ediv_add_one_mul_self (2*E-(p-1)*U) (show 0 < 2*p by omega)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (2*E-(p-1)*U)/(2*p)+1 ≤ B+P+1 by omega) (show 0 ≤ 2*p by omega)
  linarith

/-- Degree bound with the common factor reduced by a precision loss P.
    The caller sets Q = p * R, with R = Q / p. -/
theorem degree_bound {E U p B P Q R : ℤ}
    (hp : 1 ≤ p) (hq : 1 ≤ Q) (rel : Q = p * R)
    (hu : 0 ≤ U) (he : 0 ≤ 2*E+U) (hP : 0 ≤ P)
    (hb : common E U p - P ≤ B) :
    (R-1)*E - (Q-1)*B ≤ Q*(U+P+1) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (threshold (show 0 < p by omega) hb).le (show 0 ≤ Q-1 by omega)
  have h₂ := mul_nonneg (show 0 ≤ p-1 by omega) he
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ p+1 by omega) hu)
    (show 0 ≤ Q by omega)
  have h₄ := mul_nonneg (show 0 ≤ 2*p by omega) (show 0 ≤ P+1 by omega)
  apply le_of_mul_le_mul_left _ (show 0 < 2*p by omega)
  linear_combination h₁ + h₂ + h₃ + h₄ - 2*E*rel

theorem enough_jets {Q k U P : ℤ}
    (hq : 0 < Q) (hk : Q ≤ 2*k) (hu : 0 ≤ U) (hp : 0 ≤ P) :
    Q*(U+P+1) < k*(2*(U+P+1)+1) := by
  have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ U+P+1 by omega)
  linarith

theorem large_child {r g D : ℤ} (hr : 256 ≤ r) (hg : 1 ≤ g)
    (gap : g*r^2 ≤ 96*D) : 2*(r*g+1)+1 < D := by
  have h₁ := mul_nonneg (show 0 ≤ r-256 by omega) (show 0 ≤ r by omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ g by omega)
  have h₃ := mul_le_mul_of_nonneg_left hg (show 0 ≤ r by omega)
  linarith

/-- The variance numerator before dividing by the number of colors.
    Sum of these identities over all directions gives the squared
    deviation that is left after removing the common factor. -/
theorem variance (s : Finset ι) (f : ι → ℤ) :
    ∑ i ∈ s, ((s.card : ℤ)*f i - ∑ j ∈ s, f j)^2 =
    (s.card : ℤ) * ((s.card : ℤ)*(∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2) := by
  let p : ℤ := s.card
  let V : ℤ := ∑ j ∈ s, f j
  have expand (i : ι) :
      (p*f i - V)^2 = p^2*(f i)^2 - (2*p*V)*f i + V^2 := by ring
  change ∑ i ∈ s, (p*f i-V)^2 = p * (p*∑ i ∈ s, (f i)^2 - V^2)
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  unfold p V
  ring

theorem heavy_digit {p r x : ℤ} (hp : 2 ≤ p) (hr : 0 ≤ r) (hx : 3*r < 4*x) :
    p^2*r^2 < 16*(p*x-r)^2 := by
  have a := mul_le_mul_of_nonneg_right hp hr
  have b := mul_lt_mul_of_pos_left hx (show 0 < p by omega)
  have h : 0 ≤ p*r := mul_nonneg (by omega) hr
  have ht : p*r < 4*(p*x-r) := by linarith
  have hsq := mul_pos (sub_pos.mpr ht) (show 0 < 4*(p*x-r)+p*r by linarith)
  linarith

section Nilpotent

variable {R : Type*} [CommRing R]

/-- In a coefficient of order n at least card(s)-n factors must have
    contributed their constant coefficient. -/
theorem coeff_mem (I : Ideal R) (s : Finset ι) (f : ι → Polynomial R)
    (h : ∀ i ∈ s, (f i).coeff 0 ∈ I) (n : ℕ) :
    (∏ i ∈ s, f i).coeff n ∈ I ^ (s.card - n) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [Ideal.one_eq_top]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (f j).coeff 0 ∈ I :=
      fun j hj => h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Polynomial.coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨a,b⟩ hab
    have hsum : a+b=n := Finset.mem_antidiagonal.mp hab
    change (f i).coeff a * (∏ j ∈ s, f j).coeff b ∈ _
    by_cases ha : a = 0
    · subst a
      have hm := Ideal.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih hs b)
      rw [← pow_succ'] at hm
      exact Ideal.pow_le_pow_right (show s.card+1-n ≤ s.card-b+1 by omega) hm
    · have hm := (I ^ (s.card-b)).mul_mem_left ((f i).coeff a) (ih hs b)
      exact Ideal.pow_le_pow_right (show s.card+1-n ≤ s.card-b by omega) hm

theorem coeff_vanish {I : Ideal R} {P : ℕ} (nilp : I^P = ⊥)
    (s : Finset ι) (f : ι → Polynomial R) (h : ∀ i ∈ s, (f i).coeff 0 ∈ I)
    (n : ℕ) (bound : n+P ≤ s.card) :
    (∏ i ∈ s, f i).coeff n = 0 := by
  have hm : (∏ i ∈ s, f i).coeff n ∈ I^P :=
    Ideal.pow_le_pow_right (show P ≤ s.card-n by omega) (coeff_mem I s f h n)
  rwa [nilp, Ideal.mem_bot] at hm

theorem power_vanish {I : Ideal R} {P : ℕ} (nilp : I^P = ⊥)
    (f : Polynomial R) (h : f.coeff 0 ∈ I) (n e : ℕ) (bound : n+P ≤ e) :
    (f^e).coeff n = 0 := by
  simpa using coeff_vanish nilp (Finset.range e) (fun _ => f) (fun _ _ => h) n (by simpa)

end Nilpotent

end ECIdentity.TraceEnergy
#print axioms ECIdentity.TraceEnergy.column
#print axioms ECIdentity.TraceEnergy.aggregate
#print axioms ECIdentity.TraceEnergy.energy_bound
#print axioms ECIdentity.TraceEnergy.common_le
#print axioms ECIdentity.TraceEnergy.threshold
#print axioms ECIdentity.TraceEnergy.degree_bound
#print axioms ECIdentity.TraceEnergy.enough_jets
#print axioms ECIdentity.TraceEnergy.large_child
#print axioms ECIdentity.TraceEnergy.variance
#print axioms ECIdentity.TraceEnergy.heavy_digit
#print axioms ECIdentity.TraceEnergy.coeff_mem
#print axioms ECIdentity.TraceEnergy.coeff_vanish
#print axioms ECIdentity.TraceEnergy.power_vanish
