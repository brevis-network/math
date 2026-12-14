import BinaryKummer.FamilyGen

/-!
# Combining two projected tables

A coordinate vector need only have a common, possibly unknown, base. The
two bases may be chosen independently. In the first projection the extra
factor `B` comes from restricting the large-field projection to a subfield.
-/

namespace BinaryKummer.Family

open BinaryLog

variable {K U : Type*} [Field K] {m S B : ℕ}

/-- A common choice of base certifies the coordinates. Only the vector
`v` enters the computation. -/
def Coordinates (v : U → ZMod m) (x : U → K) : Prop :=
  ∃ ρ : K, ρ ^ m = 1 ∧ ∀ i, ρ ^ (v i).val = x i

/-- Multiplying the coordinates by an unknown unit just changes the
witness for the base. -/
theorem Coordinates.scale [NeZero m] {v : U → ZMod m} {x : U → K}
    (h : Coordinates v x) (c : (ZMod m)ˣ) :
    Coordinates (fun i => (c : ZMod m) * v i) x := by
  obtain ⟨ρ,hρ,hv⟩ := h
  refine ⟨ρ ^ (↑c⁻¹ : ZMod m).val, ?_, fun i => ?_⟩
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hρ, one_pow]
  rw [← pow_mul, ← hv]
  apply pow_eq_pow_of_modEq _ hρ
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul]

theorem pow_coord_add [NeZero m] {ρ : K} (hρ : ρ^m = 1) (v w : ZMod m) :
    ρ ^ (v+w).val = ρ ^ v.val * ρ ^ w.val := by
  rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq ..) hρ, pow_add]

theorem pow_coord_sub [NeZero m] {ρ : K} (hρ : ρ^m = 1) (v w : ZMod m) :
    ρ ^ (v-w).val = ρ ^ v.val / ρ ^ w.val := by
  rw [sub_eq_add_neg, pow_coord_add hρ, div_eq_mul_inv]
  congr 1
  apply eq_inv_of_mul_eq_one_right
  rw [← pow_coord_add hρ, add_neg_cancel, ZMod.val_zero, pow_zero]

theorem pow_coord_sum [NeZero m] {ρ : K} (hρ : ρ^m = 1)
    (R : Finset U) (v : U → ZMod m) :
    ρ ^ (∑ i ∈ R, v i).val = ∏ i ∈ R, ρ ^ (v i).val := by
  rw [Finset.prod_pow_eq_pow_sum]
  apply pow_eq_pow_of_modEq _ hρ
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [ZMod.natCast_zmod_val, Nat.cast_sum]

/-- Combine two coordinates, including the inverse of the extra factor. -/
def glue (B : ℕ) (hc : m.Coprime S) (v : ZMod m) (u : ZMod S) : ℕ :=
  (Nat.chineseRemainder hc (v.val * bezoutExponent m (B*S) 1)
    (u.val * bezoutExponent S m 1)).val

theorem glue_lt (hm : 0 < m) (hS : 0 < S) (hc : m.Coprime S)
    (v : ZMod m) (u : ZMod S) : glue B hc v u < m*S :=
  Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hS.ne'

theorem glue_period {ρ σ : K} (hρ : ρ^m = 1) (hσ : σ^S = 1) :
    (ρ*σ)^(m*S) = 1 := by
  rw [mul_pow, pow_mul ρ, pow_mul' σ, hρ, hσ, one_pow, one_pow, one_mul]

/-- The product of the two witnesses certifies the glued exponents. -/
theorem glue_correct (hm : 0 < m) (hS : 0 < S)
    (hc : m.Coprime S) (hB : m.Coprime B)
    {ρ σ X : K} (hρ : ρ^m = 1) (hσ : σ^S = 1) (hX : X^(m*S) = 1)
    {v : ZMod m} {u : ZMod S}
    (hv : ρ^v.val = X^(B*S)) (hu : σ^u.val = X^m) :
    (ρ*σ)^glue B hc v u = X := by
  let c := bezoutExponent m (B*S) 1
  let d := bezoutExponent S m 1
  have h₁ : B*S*c ≡ 1 [MOD m] :=
    bezoutExponent_spec hm (by rw [(hB.mul_right hc).symm.gcd_eq_one])
  have h₂ : m*d ≡ 1 [MOD S] :=
    bezoutExponent_spec hS (by rw [hc.gcd_eq_one])
  have hsum : B*S*c + m*d ≡ 1 [MOD m*S] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    constructor
    · have hz : m*d ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using h₁.add hz
    · have hz : B*S*c ≡ 0 [MOD S] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      simpa using hz.add h₂
  let r := Nat.chineseRemainder hc (v.val*c) (u.val*d)
  change (ρ*σ)^r.val = X
  rw [mul_pow, pow_eq_pow_of_modEq r.property.1 hρ,
    pow_eq_pow_of_modEq r.property.2 hσ, pow_mul ρ, pow_mul σ, hv, hu,
    ← pow_mul, ← pow_mul, ← pow_add, pow_eq_pow_of_modEq hsum hX, pow_one]

end BinaryKummer.Family
