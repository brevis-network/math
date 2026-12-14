import BinaryHecke.Weierstrass
import Mathlib.Tactic.Ring

/-!
# Binary additive signs and Artin-Schreier fibres

All sums are ordinary integer sums. In characteristic two a trace condition
can be represented by a sign, whose values sum to zero on a nontrivial line.
-/

namespace BinaryHecke.Kloosterman

open Finset Orbit

variable {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Sign of the trace to the prime field. -/
def sign (m : ℕ) (x : F) : ℤ := if tr m x = 0 then 1 else -1

omit [Fintype F] [CharP F 2] in
theorem sign_cases (x : F) : sign m x = 1 ∨ sign m x = -1 := by
  unfold sign
  split <;> simp

omit [Fintype F] [CharP F 2] in
@[simp] theorem sign_zero (m : ℕ) : sign m (0 : F) = 1 := by
  simp [sign, tr]

theorem sign_add (hf : Fintype.card F = 2^m) (x y : F) :
    sign m (x+y) = sign m x * sign m y := by
  have ht (z : F) : tr m z = 0 ∨ tr m z = 1 :=
    tr_bit (by rw [← hf, FiniteField.pow_card])
  rw [sign, tr_add, sign, sign]
  rcases ht x with hx|hx <;> rcases ht y with hy|hy <;>
    simp [hx,hy,CharTwo.add_self_eq_zero]

omit [Fintype F] in
theorem sign_sq (m : ℕ) (x : F) : sign m (x^2) = sign m x := by
  simp [sign,← tr_sq]

theorem sign_orthogonality (hf : Fintype.card F = 2^m) (a : F) :
    ∑ t, sign m (t*a) = if a=0 then (Fintype.card F : ℤ) else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  obtain ⟨w,hw⟩ := Anti.trace_one hf
  have he : (∑ t : F, sign m (t*a)) = ∑ t : F, sign m ((t+w/a)*a) :=
    Equiv.sum_comp (Equiv.addRight (w/a)) (fun t : F => sign m (t*a)) |>.symm
  have hw' : sign m w = -1 := by simp [sign,hw]
  simp_rw [add_mul, div_mul_cancel₀ _ ha, sign_add hf, hw', mul_neg_one, sum_neg_distrib] at he
  omega

theorem AS_fibre (hf : Fintype.card F = 2^m) (a : F) :
    (∑ x : F, if x^2+x = a then (1:ℤ) else 0) = 1 + sign m a := by
  by_cases ht : tr m a = 0
  · obtain ⟨c,hc⟩ := Anti.trace_one hf
    let y := Anti.sectionAS m c a
    have hy : y^2+y=a := Anti.sectionAS_spec ht hc
    have h (x : F) : x^2+x=a ↔ x=y ∨ x=y+1 := by
      rw [← hy, ← CharTwo.add_eq_zero, ← CharTwo.add_eq_zero (a := x) (b:=y),
        ← CharTwo.add_eq_zero (a := x) (b:=y+1), ← mul_eq_zero]
      grind
    have hs : univ.filter (fun x : F => x^2+x=a) = {y,y+1} := by
      ext x
      simp [h]
    have hne : y ≠ y+1 := by simp
    rw [sum_boole, hs, card_pair hne, sign, if_pos ht]
    norm_num
  · have hz (x : F) : x^2+x ≠ a := by
      intro hx
      apply ht
      rw [← hx]
      exact tr_fixed (by rw [← hf, FiniteField.pow_card])
    simp [hz, sign,ht]

omit [Fintype F] [CharP F 2] [DecidableEq F] in
private theorem shift_square {b : F} (hb : b ≠ 0) (a : F) (x : F) :
    (x*b)^2+(x*b)*b = a ↔ x^2+x = a/b^2 := by
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  ring_nf

/-- Complementary absolute trace classes account for each value twice.
This includes the inseparable fibre b = 0. -/
theorem pair_fibre (hf : Fintype.card F = 2^m) {c : F} (hc : tr m c = 1)
    (b : F) (f : F → ℤ) :
    (∑ x : F, f (x^2 + x*b)) + (∑ x : F, f (x^2+x*b + c*b^2)) =
      2 * ∑ y, f y := by
  by_cases hb : b=0
  · have hbij : Function.Bijective (fun x : F => x^2) :=
      ⟨CharTwo.sq_injective,Finite.injective_iff_surjective.mp CharTwo.sq_injective⟩
    have hh := (Equiv.ofBijective _ hbij).sum_comp f
    change ∑ x, f (x^2) = ∑ y, f y at hh
    simp [hb,hh,two_mul]
  have hsum (a : F) :
      (∑ x : F, if x^2 + x*b = a then (1:ℤ) else 0) = 1 + sign m (a/b^2) := by
    rw [← AS_fibre hf]
    let e := Equiv.mulRight₀ b hb
    refine (Fintype.sum_equiv e _ _ (fun x => ?_)).symm
    change (if x^2+x = a/b^2 then (1:ℤ) else 0) =
      (if (x*b)^2 + (x*b)*b = a then 1 else 0)
    simp only [shift_square hb]
  have expand (g : F → F) : ∑ x, f (g x) = ∑ y, (∑ x,
      if g x = y then (1:ℤ) else 0) * f y := by
    simp_rw [sum_mul]
    rw [sum_comm (f := fun y x => (if g x = y then (1:ℤ) else 0) * f y)]
    simp [ite_mul]
  rw [expand (fun x => x^2+x*b), expand (fun x => x^2+x*b+c*b^2),
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have iff' (x : F) : x^2+x*b+c*b^2 = y ↔ x^2+x*b = y+c*b^2 := by
    rw [← CharTwo.sub_eq_add y, eq_sub_iff_add_eq]
  have hsg : sign m c = -1 := by simp [sign,hc]
  simp only [iff', hsum, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb),
    sign_add hf, hsg]
  ring

end BinaryHecke.Kloosterman
