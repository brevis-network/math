import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# A single prime-power residue in a ring with nilpotents

The root and the constant coefficient of its cofactor are specified by
the input. The cofactor need not be constant in the series variable.
The digit lemma works with either a series or a truncated coefficient ring.
-/

namespace ECIdentity.FrobeniusResidue
open Finset PowerSeries
noncomputable section

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

theorem series_char (R : Type*) [CommRing R] (p : ℕ) [CharP R p] :
    CharP R⟦X⟧ p :=
  charP_of_injective_ringHom (f := (C : R →+* R⟦X⟧)) C_injective p

theorem digit_change {a b : R} (p i : ℕ) [Fact p.Prime] [CharP R p]
    (h : (a-b)^(p^i) = 0) (u : ℕ) :
    a^(p^i*u) = b^(p^i*u) := by
  rw [sub_pow_char_pow, sub_eq_zero] at h
  rw [pow_mul, pow_mul, h]

theorem digits {ι : Type*} (I : Finset ι) (a : R) (b : ι → R)
    (p : ℕ) [Fact p.Prime] [CharP R p] (j u : ι → ℕ)
    (h : ∀ i ∈ I, (a-b i)^(p^(j i)) = 0) :
    a^(∑ i ∈ I, p^(j i)*u i) = ∏ i ∈ I, (b i)^(p^(j i)*u i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i hi => digit_change p (j i) (h i hi) (u i)

variable {m e : ℕ} {v : R}

def kernel (m : ℕ) (v : R) : R⟦X⟧ :=
  ∑ i ∈ range (m+1), (C v)^i * X^(m-i)

theorem cauchy (A : R⟦X⟧) (v : R) (m : ℕ) :
    coeff m (A * kernel m v) = ∑ i ∈ range (m+1), coeff i A * v^i := by
  rw [kernel, mul_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ m := by simpa using hi
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (by omega), show m-(m-i)=i by omega,
    ← map_pow, coeff_mul_C]

theorem kernel_mul (hv : v^(m+1) = 0) :
    kernel m v * (X-C v) = X^(m+1) := by
  have h := geom_sum₂_mul (C v : R⟦X⟧) X (m+1)
  rw [← map_pow, hv, map_zero, zero_sub] at h
  rw [kernel, ← neg_sub (C v : R⟦X⟧) X, mul_neg]
  simpa only [Nat.add_sub_cancel, neg_neg] using congrArg Neg.neg h

theorem shift_pow (p : ℕ) [Fact p.Prime] [CharP R p] (hp : p^e = m+1)
    (hv : v^(m+1) = 0) : (X-C v : R⟦X⟧)^(m+1) = X^(m+1) := by
  letI := series_char R p
  rw [← hp, sub_pow_char_pow, hp, ← map_pow, hv, map_zero, sub_zero]

theorem shift_kernel (p : ℕ) [Fact p.Prime] [CharP R p] (hp : p^e = m+1)
    (hv : v^(m+1) = 0) : (X-C v : R⟦X⟧)^m = kernel m v := by
  apply mul_X_pow_injective (k := m+1)
  change (X-C v)^m * X^(m+1) = kernel m v * X^(m+1)
  conv_lhs => rw [← kernel_mul hv]
  rw [← mul_assoc, mul_comm ((X-C v)^m), mul_assoc, ← pow_succ, shift_pow p hp hv]

theorem tail_power (D : R⟦X⟧) (p : ℕ) [Fact p.Prime] [CharP R p] (hp : p^e = m+1) :
    ∃ T : R⟦X⟧, D^(m+1) = C ((constantCoeff D)^(m+1)) + T*X^(m+1) := by
  letI := series_char R p
  have h : X ∣ D - C (constantCoeff D) := by rw [X_dvd_iff]; simp
  obtain ⟨T,hT⟩ := h
  refine ⟨T^(m+1), ?_⟩
  have he := congrArg (fun a : R⟦X⟧ => a^(p^e)) hT
  dsimp at he
  rw [sub_pow_char_pow, mul_pow, ← map_pow, hp, mul_comm (X^(m+1))] at he
  rw [sub_eq_iff_eq_add.mp he, add_comm]

theorem coefficient {f D : R⟦X⟧} (A : R⟦X⟧) (p : ℕ)
    [Fact p.Prime] [CharP R p] (hp : p^e = m+1)
    (hv : v^(m+1) = 0) (hf : f = (X-C v)*D) :
    coeff m (A * derivative R f * f^m) =
      (constantCoeff D)^(m+1) * (∑ i ∈ range (m+1), coeff i A * v^i) := by
  obtain ⟨T,hT⟩ := tail_power D p hp
  have hd : derivative R f = D + (X-C v) * derivative R D := by
    simp [hf, Derivation.leibniz, smul_eq_mul, add_comm]
  have hs : A * derivative R f * f^m =
      (A * (X-C v)^m) * D^(m+1) + (A * derivative R D * D^m) * (X-C v)^(m+1) := by
    rw [hd, hf, mul_pow, pow_succ, pow_succ]
    ring
  rw [hs, hT, shift_pow p hp hv, shift_kernel p hp hv, mul_add, ← mul_assoc,
    map_add, map_add, coeff_mul_X_pow', coeff_mul_X_pow', if_neg (by omega),
    if_neg (by omega), add_zero, add_zero, coeff_mul_C, cauchy, mul_comm]

#print axioms series_char
#print axioms digit_change
#print axioms digits
#print axioms cauchy
#print axioms kernel_mul
#print axioms shift_pow
#print axioms shift_kernel
#print axioms tail_power
#print axioms coefficient

end
end ECIdentity.FrobeniusResidue
