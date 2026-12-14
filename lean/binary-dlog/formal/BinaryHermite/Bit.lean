import BinaryHermite.Basic
import BinaryHermite.Lucas

/-!
# Separating the low trace by two binary Hasse operators

The trace has been multiplied by `X^Q`, so every exponent below is
nonnegative. On a polynomial with residues less than `h`, the positive
trace terms survive precisely at `2*h` and `4*h`, and the negative
trace terms survive precisely at `4*h`. The final operator translates
every surviving exponent by the same amount.
-/

namespace BinaryHermite

open Polynomial Finset

variable {K : Type*} [Field K] {d r Q h n : ℕ} {L : K[X]}

/-- The exact coefficients at the shifted exponents. -/
theorem coeff_E (h : ℕ) (L : K[X]) (n : ℕ) :
    (E h L).coeff (n+4*h) =
      ((n.choose (4*h):K) + n.choose (2*h)) * L.coeff n := by
  rw [E, coeff_X_pow_mul, coeff_add, coeff_X_hasse, coeff_X_hasse, add_mul]

theorem coeff_E_lt (L : K[X]) {n h : ℕ} (hn : n < 4*h) : (E h L).coeff n = 0 := by
  rw [E, coeff_X_pow_mul', if_neg (by omega)]

/-- The operator cannot shift any coefficient by a distance other than `4*h`. -/
theorem support_E (he : (E h L).coeff n ≠ 0) :
    ∃ m, L.coeff m ≠ 0 ∧ n = m+4*h := by
  have hn : 4*h ≤ n := le_of_not_gt fun hlt => he (coeff_E_lt L hlt)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨m,fun hm => he ?_, rfl⟩
  rw [coeff_E, hm, mul_zero]

theorem E_add (h : ℕ) (L M : K[X]) : E h (L+M) = E h L + E h M := by
  simp only [E, map_add, mul_add]
  abel

theorem E_sub (h : ℕ) (L M : K[X]) : E h (L-M) = E h L - E h M := by
  simp only [E, map_sub]
  ring

theorem E_C_mul (h : ℕ) (a : K) (L : K[X]) : E h (C a * L) = C a * E h L := by
  simp only [E, C_mul', map_smul, mul_smul_comm, ← smul_add]

theorem E_sum {ι : Type*} (h : ℕ) (s : Finset ι) (f : ι → K[X]) :
    E h (∑ i ∈ s, f i) = ∑ i ∈ s, E h (f i) := by
  simp only [E, map_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

namespace Bit

/-- Middle half of a period of length `8*h`. -/
def middle (h n : ℕ) : Prop := 2*h ≤ n % (8*h) ∧ n % (8*h) < 6*h

theorem period (p : Size d r Q h) : 8*h ∣ Q := by
  have hle : 8*h ≤ Q := by have := p.high; have := p.hQ; omega
  obtain ⟨k,hk⟩ := p.hpow
  obtain ⟨l,hl⟩ := p.Qpow
  have he : 8*h = 2^(k+3) := by rw [hk,pow_add]; ring
  rw [he, hl] at hle ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)

theorem low (p : Size d r Q h) (hn : n % Q < h) : n % (8*h) < h := by
  rw [← Nat.mod_mod_of_dvd n (period p), Nat.mod_eq_of_lt (by omega : n % Q < 8*h)]
  exact hn

theorem multiple {a : ℕ} (h₁ : 8*h ∣ a) (h₂ : n % (8*h) < h) :
    ¬ middle h (a+n) := by
  have he := Nat.modEq_zero_iff_dvd.mpr h₁
  have hm : (a+n) % (8*h) = n % (8*h) := by
    have hx := he.add_right n
    rw [zero_add] at hx
    exact hx
  unfold middle
  rw [hm]
  omega

theorem small_pos {a : ℕ} (ha : a ≤ 4*h) (hn : n % (8*h) < h) :
    middle h (a+n) ↔ 2*h ≤ a+n%(8*h) := by
  have hm : (a+n) % (8*h) = a+n%(8*h) :=
    Nat.mod_eq_of_modEq ((Nat.mod_modEq n (8*h)).symm.add_left a) (by omega)
  unfold middle
  rw [hm]
  omega

theorem small_neg {a : ℕ} (ha : a ≤ 4*h) (hn : n % (8*h) < h) :
    middle h (8*h-a+n) ↔ 8*h-a+n%(8*h) < 6*h := by
  have he := ((Nat.mod_modEq n (8*h)).symm.add_left (8*h-a))
  unfold middle
  rw [show (8*h-a+n) % (8*h) = (8*h-a+n%(8*h)) % (8*h) from he]
  by_cases ht : 8*h-a+n%(8*h) < 8*h
  · rw [Nat.mod_eq_of_lt ht]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 8*h-a+n%(8*h) ≥ 8*h),
      Nat.mod_eq_of_lt (by omega : 8*h-a+n%(8*h)-8*h < 8*h)]
    omega

theorem cutoff (p : Size d r Q h) {k : ℕ} (hk : h = 2^k) :
    k+2 < Q.log2 := by
  obtain ⟨l,hl⟩ := p.Qpow
  have hq : 4*h < Q := by have := p.hQ; have := p.hd; have := p.high; omega
  rw [hl, Nat.log2_two_pow]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [← hl,pow_add, ← hk]
  omega

theorem term_lt (p : Size d r Q h) {i : ℕ} (hi : i < Q.log2) : 2^i < Q := by
  obtain ⟨l,hl⟩ := p.Qpow
  rw [hl,Nat.log2_two_pow] at hi
  rw [hl]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hi

/-- A positive trace exponent can only toggle either of the two selected
bits when its own index is one of those positions. -/
theorem positive (p : Size d r Q h) {k : ℕ} (hk : h = 2^k) (i : ℕ)
    (hn : n%Q < h) : middle h (Q+2^i+n) ↔ i = k+1 ∨ i = k+2 := by
  have h₀ := low p hn
  have hQ := Nat.modEq_zero_iff_dvd.mpr (period p)
  have he : Q+2^i+n ≡ 2^i+n [MOD 8*h] := by
    simpa only [zero_add] using (hQ.add_right (2^i)).add_right n
  have hiff : middle h (Q+2^i+n) ↔ middle h (2^i+n) := by
    unfold middle
    rw [show (Q+2^i+n)%(8*h)=(2^i+n)%(8*h) from he]
  rw [hiff]
  by_cases hi : k+3 ≤ i
  · have hd : 8*h ∣ 2^i := by
      rw [show 8*h=2^(k+3) by rw [hk,pow_add]; ring]
      exact Nat.pow_dvd_pow _ hi
    exact iff_of_false (multiple hd h₀) (by omega)
  have hle : 2^i ≤ 4*h := by
    rw [show 4*h=2^(k+2) by rw [hk,pow_add]; ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [small_pos hle h₀]
  by_cases hs : i ≤ k
  · have hsmall : 2^i ≤ h := hk.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hs
    omega
  · have hlarge : 2*h ≤ 2^i := by
      rw [hk,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- On the negative side the borrowed low bits cancel except at the
larger of the two selected positions. -/
theorem negative (p : Size d r Q h) {k : ℕ} (hk : h = 2^k) {i : ℕ}
    (hi : i < Q.log2) (hn : n%Q < h) :
    middle h (Q-2^i+n) ↔ i = k+2 := by
  have h₀ := low p hn
  have hQ := Nat.modEq_zero_iff_dvd.mpr (period p)
  have hlt := term_lt p hi
  by_cases hbig : k+3 ≤ i
  · have hd : 8*h ∣ 2^i := by
      rw [show 8*h=2^(k+3) by rw [hk,pow_add]; ring]
      exact Nat.pow_dvd_pow _ hbig
    exact iff_of_false (multiple (Nat.dvd_sub (period p) hd) h₀) (by omega)
  have hle : 2^i ≤ 4*h := by
    rw [show 4*h=2^(k+2) by rw [hk,pow_add]; ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : Q-2^i+n ≡ 8*h-2^i+n [MOD 8*h] :=
    (Nat.ModEq.sub_right hlt.le (by omega)
      (hQ.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm)).add_right _
  have hiff : middle h (Q-2^i+n) ↔ middle h (8*h-2^i+n) := by
    unfold middle
    rw [show (Q-2^i+n)%(8*h)=(8*h-2^i+n)%(8*h) from he]
  rw [hiff, small_neg hle h₀]
  by_cases heq : i = k+2
  · have ht : 2^i = 4*h := by rw [heq,pow_add,hk]; ring
    omega
  · have ht : 2^i ≤ 2*h := by
      rw [hk,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

end Bit

variable [CharP K 2]

/-- Every monomial in a shifted sparse polynomial makes the same decision
when the indicated residue test is independent of the low exponent. -/
theorem E_select (p : Size d r Q h) (hw : W Q h L) (a : ℕ)
    (hit : Prop) [Decidable hit]
    (hs : ∀ j : ℕ, j%Q < h → (Bit.middle h (a+j) ↔ hit)) :
    E h (X^a * L) = if hit then X^(a+4*h) * L else 0 := by
  have he :
      X^(4*h) * hasseDeriv (4*h) (X^a * L) +
        X^(2*h) * hasseDeriv (2*h) (X^a * L) = if hit then X^a*L else 0 := by
    ext j
    rw [coeff_add, coeff_X_hasse, coeff_X_hasse, ← add_mul, choose_pair K j p.hpow]
    by_cases hz : (X^a * L).coeff j = 0
    · rw [hz, mul_zero]
      split <;> simp only [hz,coeff_zero]
    have ha : a ≤ j := by
      by_contra! hlt
      rw [coeff_X_pow_mul', if_neg (by omega)] at hz
      exact hz rfl
    rw [coeff_X_pow_mul', if_pos ha] at hz
    have h := hs _ (hw _ hz)
    rw [Nat.add_sub_of_le ha, Bit.middle] at h
    rw [if_congr h rfl rfl]
    split <;> simp
  rw [E,he]
  split
  · rw [← mul_assoc, ← pow_add, Nat.add_comm a]
  · rw [mul_zero]

/-- The operator vanishes on the low-residue subspace. -/
theorem E_zero (p : Size d r Q h) (hw : W Q h L) : E h L = 0 := by
  have e := E_select p hw 0 False (fun j hj => by
    have hlow := Bit.low p hj
    rw [zero_add, Bit.middle]
    exact iff_of_false (fun h => by omega) id)
  simpa only [pow_zero,one_mul,if_false] using e

/-- The constant part of the shifted trace drops out as well. -/
theorem E_period (p : Size d r Q h) (hw : W Q h L) : E h (X^Q * L) = 0 := by
  have e := E_select p hw Q False (fun _ hn =>
    iff_of_false (Bit.multiple (Bit.period p) (Bit.low p hn)) id)
  exact e

private theorem E_term (p : Size d r Q h) (c : K) (hw : W Q h L)
    {k : ℕ} (hk : h = 2^k) (i : ℕ) (hi : i < Q.log2) :
    E h ((X^(Q+2^i) + C (c^(2^i)) * X^(Q-2^i)) * L) =
      (if i = k+1 then X^(Q+6*h)*L else 0) +
      (if i = k+2 then X^(Q+8*h)*L + C (c^(4*h)) * (X^Q*L) else 0) := by
  rw [add_mul, mul_assoc (C _), E_add, E_C_mul,
    E_select p hw _ (i = k+1 ∨ i = k+2) (fun _ hj => Bit.positive p hk i hj),
    E_select p hw _ (i = k+2) (fun _ hj => Bit.negative p hk hi hj)]
  have hQ : 4*h ≤ Q := by have := p.hQ; have := p.high; omega
  by_cases h₁ : i = k+1
  · have hbit : 2^i = 2*h := by rw [h₁,pow_succ',hk]
    rw [if_pos (Or.inl h₁), if_neg (by omega : i ≠ k+2), if_pos h₁, hbit,
      show Q+2*h+4*h=Q+6*h by omega,mul_zero,if_neg (by omega : i ≠ k+2)]
  by_cases h₂ : i = k+2
  · have hbit : 2^i = 4*h := by rw [h₂,pow_add,hk]; ring
    rw [if_pos (Or.inr h₂), if_pos h₂, if_neg h₁, hbit, zero_add,
      show Q+4*h+4*h=Q+8*h by omega,Nat.sub_add_cancel hQ,if_pos h₂]
  rw [if_neg (by omega : ¬(i=k+1 ∨ i=k+2)), if_neg h₂, if_neg h₁, mul_zero, if_neg h₂]

/-- The two positive monomials and the one negative monomial yield
the shifted determinant, for any constants `η` and `c`. -/
theorem E_U (p : Size d r Q h) (η c : K) (hw : W Q h L) :
    E h (U Q η c * L) = X^Q * Δ h c * L := by
  obtain ⟨k,hk⟩ := p.hpow
  have h₂ := Bit.cutoff p hk
  have h₁ : k+1 < Q.log2 := by omega
  rw [U, add_mul, E_add, mul_assoc (C η), E_C_mul, E_period p hw, mul_zero,
    zero_add, Finset.sum_mul, E_sum]
  rw [Finset.sum_congr rfl (fun i hi => E_term p c hw hk i (Finset.mem_range.mp hi)),
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr h₁), if_pos (Finset.mem_range.mpr h₂)]
  rw [Δ, pow_add, pow_add]
  ring

end BinaryHermite
