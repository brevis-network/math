import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite identities for a multiplicative character in a product algebra
and for separating two values of a fixed-algebra element. -/
namespace ECIdentity.ShortCharacters

open Finset

section RingSum
variable {R : Type*} [CommRing R]

theorem shift_sum (x : R) (m : ℕ) (hx : x^m=1) :
    x * ∑ i ∈ range m, x ^ i = ∑ i ∈ range m, x ^ i := by
  have h := mul_geom_sum x m
  rw [hx,sub_self,sub_mul,one_mul,sub_eq_zero] at h
  exact h

theorem pow_shift_sum (x : R) (m j : ℕ) (hx : x^m=1) :
    x^j * ∑ i ∈ range m, x ^ i = ∑ i ∈ range m, x ^ i := by
  induction j with
  | zero => rw [pow_zero,one_mul]
  | succ j ih => rw [pow_succ,mul_assoc,shift_sum _ _ hx,ih]

theorem square_sum (x : R) (m : ℕ) (hx : x^m=1) :
    (∑ i ∈ range m, x ^ i)^2 = (m : R) * ∑ i ∈ range m, x^i := by
  rw [pow_two,Finset.sum_mul]
  simp only [pow_shift_sum x m _ hx, sum_const,card_range,nsmul_eq_mul]

theorem projector (x a : R) (m : ℕ) (hx : x^m=1) (ha : a*(m:R)=1) :
    (a * ∑ i ∈ range m, x ^ i)^2 = a * ∑ i ∈ range m, x ^ i := by
  rw [mul_pow,square_sum _ _ hx,pow_two,←mul_assoc,mul_assoc a a,ha,mul_one]

theorem isolate {ι : Type*} (T : Finset ι) (f : ι → R) (j : ι)
    (hj : j ∈ T) (h1 : f j=1) (h0 : ∀ i ∈ T, i≠j → f i=0) :
    ∑ i ∈ T, f i = 1 := by
  rw [Finset.sum_eq_single_of_mem j hj h0,h1]

theorem select_nonzero {ι : Type*} (T : Finset ι) (f : ι → R)
    (hs : ∑ i ∈ T, f i ≠ 0) : ∃ i ∈ T, f i ≠ 0 := by
  by_contra! h
  exact hs (Finset.sum_eq_zero h)
end RingSum

section Split
variable {K : Type*} [Field K]

theorem in_field [DecidableEq K] (x : K) (m : ℕ) (hx : x^m=1) (hm : (m:K)≠0) :
    (∑ i ∈ range m, x^i) / (m:K) = if x=1 then (1:K) else 0 := by
  by_cases e : x=1
  · subst x
    simp [div_self hm]
  · rw [if_neg e,geom_sum_eq e,hx,sub_self,zero_div,zero_div]

theorem component_hit [DecidableEq K] (g z : K) (m i : ℕ)
    (hg : g^m=1) (hz : z^m=1) (hn : z≠0) (hm : (m:K)≠0) :
    (∑ j ∈ range m, (g^i/z)^j)/(m:K)=if g^i=z then (1:K) else 0 := by
  have hx : (g^i/z)^m=1 := by
    rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul,hg,hz,one_pow,div_one]
  rw [in_field _ _ hx hm]
  simp only [div_eq_one_iff_eq hn]

omit [Field K] in
theorem component_separation {ι : Type*} (v : ι → K) (x : K)
    (a : ι) (ha : v a=x) (b c : ι) (hbc : v b≠v c) :
    (∃ i, v i=x) ∧ ∃ i, v i≠x := by
  refine ⟨⟨a,ha⟩,?_⟩
  by_contra! h
  exact hbc ((h b).trans (h c).symm)

theorem ratio_injective (x y a b : K) (hxy : x≠y) (ha : y+a≠0) (hb : y+b≠0)
    (eq : (x+a)/(y+a)=(x+b)/(y+b)) : a=b := by
  have h := (div_eq_div_iff ha hb).mp eq
  have z : (x-y)*(b-a)=0 := by linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hxy))).symm

theorem ratio_root (x y a : K) (c : ℕ) (hy : y+a≠0)
    (heq : (x+a)^c=(y+a)^c) : ((x+a)/(y+a))^c=1 := by
  rw [div_pow,heq,div_self (pow_ne_zero c hy)]

theorem bad_shift_bound (x y : K) (hxy : x≠y) (c : ℕ) (hc : 0<c)
    (S : Finset K) (hy : ∀ a ∈ S, y+a≠0)
    (heq : ∀ a ∈ S, (x+a)^c=(y+a)^c) : S.card≤c := by
  classical
  let f (a : K) := (x+a)/(y+a)
  let T := (Polynomial.nthRoots c (1:K)).toFinset
  have hmap : Set.MapsTo f ↑S ↑T := by
    intro a ha
    change f a ∈ (Polynomial.nthRoots c (1:K)).toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots hc]
    exact ratio_root _ _ _ _ (hy a ha) (heq a ha)
  have inj : Set.InjOn f ↑S := by
    intro a ha b hb eq
    exact ratio_injective _ _ _ _ hxy (hy a ha) (hy b hb) eq
  exact (Finset.card_le_card_of_injOn f hmap inj).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots c (1:K)))

theorem find_shift (x y : K) (hxy : x≠y) (c : ℕ) (hc : 0<c)
    (S : Finset K) (hs : c<S.card) :
    ∃ a ∈ S, y+a=0 ∨ (x+a)^c≠(y+a)^c := by
  by_contra! h
  exact (Nat.not_le_of_lt hs) (bad_shift_bound x y hxy c hc S
    (fun a ha => (h a ha).1) (fun a ha => (h a ha).2))
end Split

section Bookkeeping
theorem carry (B u x y x' y' z : ℤ) :
    x+u*y+B*(x'+u*y'+B*z)=(x+u*y)+B*(x'+u*y')+B^2*z := by ring

theorem signed_coefficient (B u r s z x : ℤ) :
    x*(r+u*s+B*z)=x*r+u*(x*s)+B*(x*z) := by ring

theorem root_increment (r s k : ℕ) (he : s=r*k) (hne : r≠s)
    (hs : 1≤s) : 2*r≤s := by
  have hk : 2≤k := by
    by_contra! hn
    have : k=0 ∨ k=1 := by omega
    rcases this with h|h
    · rw [h,Nat.mul_zero] at he
      omega
    · rw [h,Nat.mul_one] at he
      omega
  rw [he,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hk

theorem optimum {t : ℚ} (ht : 0<t) : 2 ≤ 2/t+t/2 := by
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [add_mul,div_mul_cancel₀ _ ht.ne']
  nlinarith [sq_nonneg (t-2)]
end Bookkeeping

#print axioms shift_sum
#print axioms pow_shift_sum
#print axioms square_sum
#print axioms projector
#print axioms isolate
#print axioms select_nonzero
#print axioms in_field
#print axioms component_hit
#print axioms component_separation
#print axioms ratio_injective
#print axioms ratio_root
#print axioms bad_shift_bound
#print axioms find_shift
#print axioms carry
#print axioms signed_coefficient
#print axioms root_increment
#print axioms optimum

end ECIdentity.ShortCharacters
