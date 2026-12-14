import BitDLPArithmetic

/-!
# Validation of binary polynomial inputs

The factor test allows words of arbitrary length, including zero padding.
Every polynomial over `ZMod 2` has such a representation. The only unit
is one, and a positive prescribed degree excludes that case.
-/

namespace BitDLP

open BinaryDLP (poly)
open Polynomial

private theorem factor_iff (f u v : Word) :
    (∀ i, bit f i = mul (bit u) (bit v) i) ↔ poly f = poly u * poly v := by
  rw [Polynomial.ext_iff]
  exact forall_congr' fun i => by
    rw [PublicAudit.coeffPoly, mul_eq, bit_eq_iff]
    rfl

private theorem one_iff (u : Word) :
    (∀ i, bit u i = bit [true] i) ↔ poly u = 1 := by
  rw [← poly_one, Polynomial.ext_iff]
  exact forall_congr' fun i => by
    rw [PublicAudit.coeffPoly, PublicAudit.coeffPoly, bit_eq_iff]
    rfl

private theorem eq_one_of_unit {p : Polynomial (ZMod 2)} (hu : IsUnit p) : p = 1 := by
  have h : p.leadingCoeff = 0 ∨ p.leadingCoeff = 1 :=
    (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
  have hm : p.Monic := h.resolve_left (leadingCoeff_ne_zero.mpr hu.ne_zero)
  exact hm.eq_one_of_isUnit hu

/-- The unqualified bitwise factor test admits the constant unit. -/
theorem noFactors_iff (f : Word) :
    NoFactors f ↔ poly f = 1 ∨ Irreducible (poly f) := by
  simp only [NoFactors, factor_iff, one_iff]
  constructor
  · intro h
    by_cases hu : IsUnit (poly f)
    · exact Or.inl (eq_one_of_unit hu)
    refine Or.inr ⟨hu, ?_⟩
    intro p q he
    have hp := PublicAudit.polyDigits (Nat.lt_succ_self p.natDegree)
    have hq := PublicAudit.polyDigits (Nat.lt_succ_self q.natDegree)
    have hfac := h _ _ (he.trans (congrArg₂ (· * ·) hp.symm hq.symm))
    rw [hp, hq] at hfac
    rcases hfac with rfl | rfl
    · exact Or.inl isUnit_one
    · exact Or.inr isUnit_one
  · intro h u v he
    rcases h with hu | hi
    · exact Or.inl (eq_one_of_unit (IsUnit.of_mul_eq_one _ (he.symm.trans hu)))
    · exact (hi.isUnit_or_isUnit he).imp eq_one_of_unit eq_one_of_unit

theorem noFactors_iff_irreducible (f : Word) (hd : 0 < (poly f).natDegree) :
    NoFactors f ↔ Irreducible (poly f) := by
  have hn : poly f ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    exact (Nat.lt_irrefl 0) hd
  rw [noFactors_iff, or_iff_right hn]

/-- The last prescribed bit is the leading coefficient because every
coefficient beyond the input word is zero. -/
theorem top_bit_iff {n : Nat} {f : Word} (hl : f.length = n + 1) :
    bit f n = true ↔ (poly f).Monic ∧ (poly f).natDegree = n := by
  have hd : (poly f).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [PublicAudit.coeffPoly, List.getElem?_eq_none (hl.le.trans hi)]
    rfl
  have hc : bit f n = true ↔ (poly f).coeff n = 1 := by
    rw [PublicAudit.coeffPoly]
    exact (bit_eq_iff (bit f n) true).symm
  rw [hc]
  constructor
  · intro h
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd h,
      natDegree_eq_of_le_of_coeff_ne_zero hd (h.trans_ne one_ne_zero)⟩
  · rintro ⟨hm, he⟩
    exact he ▸ hm.coeff_natDegree

theorem valid_iff (n : Nat) (f g h : Word) :
    Valid n f g h ↔ BinaryDLP.Valid n f g h := by
  constructor
  · rintro ⟨hn, hl, ht, hf, rest⟩
    obtain ⟨hm, hd⟩ := (top_bit_iff hl).mp ht
    exact ⟨hn, hl, hm, hd, (noFactors_iff_irreducible f (hn.trans_eq hd.symm)).mp hf, rest⟩
  · rintro ⟨hn, hl, hm, hd, hi, rest⟩
    exact ⟨hn, hl, (top_bit_iff hl).mpr ⟨hm, hd⟩, (noFactors_iff f).mpr (.inr hi), rest⟩

end BitDLP
