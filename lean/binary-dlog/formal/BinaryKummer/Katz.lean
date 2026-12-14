import BinaryKummer.Lift
import BinaryLog.PrimePower
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith

/-!
# A linear table generates from the character-sum bound

The character-sum estimate is an explicit external hypothesis. No
computation with complex numbers enters the algorithm. The proof builds
a separating complex character from any common annihilating exponent
that is not a multiple of the group order.
-/

namespace BinaryKummer.Katz

open BinaryLog.PrimePower

variable {K L : Type*} [Fintype K] [Field L] [Fintype L] {D q d : ℕ}

omit [Fintype K] in
/-- A failure of joint generation would make a nontrivial character
identically one on the table. -/
theorem witness (z : K → L) (hL : Fintype.card L - 1 = D)
    (hz : ∀ i, z i ≠ 0) (h : ¬ Faithful z D) :
    ∃ χ : L →*₀ ℂ, (∃ x : L, x ≠ 0 ∧ χ x ≠ 1) ∧ ∀ i, χ (z i) = 1 := by
  classical
  have hd : 0 < D := by rw [← hL]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  let _ : NeZero D := ⟨hd.ne'⟩
  unfold Faithful at h
  push Not at h
  obtain ⟨r, hr, hbad⟩ := h
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hoa : orderOf a = D := by rw [ha, Nat.card_units, Nat.card_eq_fintype_card, hL]
  have hpa : IsPrimitiveRoot (a : L) D := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hoa)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / D)
  have hζ : IsPrimitiveRoot ζ D := Complex.isPrimitiveRoot_exp D hd.ne'
  have hcard : Fintype.card L = D+1 := by have := Fintype.one_lt_card (α := L); omega
  have hroot : (ζ^r)^D = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  obtain ⟨χ, hχ⟩ := Lift.exists_character a hcard hoa (ζ^r) hroot
  refine ⟨χ, ⟨(a:L), a.ne_zero, ?_⟩, ?_⟩
  · rw [hχ]
    exact fun he => hbad (hζ.dvd_of_pow_eq_one r he)
  · intro i
    have hi : z i ^ D = 1 := by rw [← hL, FiniteField.pow_card_sub_one_eq_one _ (hz i)]
    obtain ⟨t, _, ht⟩ := hpa.eq_pow_of_pow_eq_one hi
    have hdv : D ∣ t*r := hpa.dvd_of_pow_eq_one _ (by rw [pow_mul, ht, hr i])
    rw [← ht, map_pow, hχ, pow_right_comm, ← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((IsPrimitiveRoot.iff_orderOf.mp hζ).symm ▸ hdv)

/-- Any strict bound below the cardinality of the table suffices. -/
theorem faithful_of_strict (z : K → L) (hL : Fintype.card L - 1 = D)
    (hz : ∀ i, z i ≠ 0)
    (hbound : ∀ χ : L →*₀ ℂ, (∃ x : L, x ≠ 0 ∧ χ x ≠ 1) →
      ‖∑ i, χ (z i)‖ < (Fintype.card K : ℝ)) : Faithful z D := by
  by_contra h
  obtain ⟨χ, hχ, he⟩ := witness z hL hz h
  have hc := hbound χ hχ
  simp [he] at hc

/-- Specialization of the strict-bound argument to the Kummer parameters.
The usual estimate (d−1)q is the only character-sum input. -/
theorem faithful (z : K → L) (hq : 4 ≤ q) (hd : d = q-1)
    (hK : Fintype.card K = q^2) (hL : Fintype.card L - 1 = D)
    (hz : ∀ i, z i ≠ 0)
    (hbound : ∀ χ : L →*₀ ℂ, (∃ x : L, x ≠ 0 ∧ χ x ≠ 1) →
      ‖∑ i, χ (z i)‖ ≤ ((d:ℝ)-1)*q) : Faithful z D := by
  apply faithful_of_strict z hL hz
  intro χ hχ
  apply lt_of_le_of_lt (hbound χ hχ)
  rw [hK, hd, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one, Nat.cast_pow]
  have hq' : 0 < (q:ℝ) := by positivity
  nlinarith

end BinaryKummer.Katz
