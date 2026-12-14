import BinaryTwo.Basic

/-!
# Isolating one trace power by a coefficient projection

The trace polynomial U contains an initial shift by s. We remove only
the further shift by s/4 in the projection. The recovered polynomial
therefore equals X^s A, and the cleared difference test moves exponents
by an amount in the interval [s/4, 5s/4].
-/

noncomputable section

namespace BinaryTwo

open BinaryHermite Polynomial Finset

variable {K : Type*} [Field K] {d s n i j : ℕ} {A B Z : K[X]}

/-- Select the block at quarter-period and shift it to the low residues. -/
def Qproj (d s : ℕ) (Z : K[X]) : K[X] :=
  ∑ n ∈ range (Z.natDegree+1), monomial n (if n%s < 2*d+2 then Z.coeff (n+s/4) else 0)

/-- Clear the trace shift before testing whether the remainder is sparse. -/
def Dproj (d s : ℕ) (η c : K) (Z : K[X]) : K[X] :=
  X^s * Z - U s η c * Qproj d s Z

theorem Qproj_coeff (d s : ℕ) (Z : K[X]) (n : ℕ) :
    (Qproj d s Z).coeff n = if n%s < 2*d+2 then Z.coeff (n+s/4) else 0 := by
  simp only [Qproj, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (show Z.natDegree < n+s/4 by omega), ite_self]

theorem Qproj_W (d s : ℕ) (Z : K[X]) : W s (2*d+2) (Qproj d s Z) := by
  intro n hn
  by_contra he
  exact hn (by rw [Qproj_coeff, if_neg he])

theorem Qproj_input (d s : ℕ) (Z : K[X]) (n : ℕ) (hn : (Qproj d s Z).coeff n ≠ 0) :
    Z.coeff (n+s/4) ≠ 0 := by
  have hl := Qproj_W d s Z n hn
  rwa [Qproj_coeff, if_pos hl] at hn

theorem Qproj_sub (d s : ℕ) (A B : K[X]) :
    Qproj d s (A-B) = Qproj d s A - Qproj d s B := by
  ext n
  rw [Qproj_coeff, coeff_sub, coeff_sub, Qproj_coeff, Qproj_coeff]
  split <;> simp

theorem Qproj_add (d s : ℕ) (A B : K[X]) :
    Qproj d s (A+B) = Qproj d s A + Qproj d s B := by
  ext n
  rw [Qproj_coeff, coeff_add, coeff_add, Qproj_coeff, Qproj_coeff]
  split <;> simp

theorem Dproj_sub (d s : ℕ) (η c : K) (A B : K[X]) :
    Dproj d s η c (A-B) = Dproj d s η c A - Dproj d s η c B := by
  rw [Dproj, Dproj, Dproj, Qproj_sub, mul_sub, mul_sub]
  abel

namespace Projection

private theorem log_facts (p : Size d s) :
    2 ≤ s.log2 ∧ 2^s.log2 = s ∧ 2^(s.log2-2) = s/4 := by
  have hs : 4 ≤ s := by have := p.hd; have := p.hs; omega
  obtain ⟨k,rfl⟩ := p.spow
  rw [Nat.log2_two_pow]
  have hk : 2 ≤ k := by
    by_contra hn
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 1 by omega)
    omega
  refine ⟨hk,rfl,?_⟩
  have he : 2^(k-2)*4=2^k := by
    rw [show 4 = 2^2 by decide, ← pow_add, Nat.sub_add_cancel hk]
  omega

private theorem half (p : Size d s) (hi : i < s.log2) : 2^i ≤ s/2 := by
  have he := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_of_lt hi)
  rw [pow_succ, (log_facts p).2.1] at he
  omega

private theorem only_quarter (p : Size d s)
    (h₁ : s/8 < 2^i) (h₂ : 2^i < s/2) : i = s.log2-2 := by
  have hl := (log_facts p).2.1
  by_cases h : i+3 ≤ s.log2
  · have he := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    rw [pow_add, hl] at he
    omega
  by_cases h' : s.log2 ≤ i+1
  · have he := Nat.pow_le_pow_right (show 0 < 2 by decide) h'
    rw [pow_succ, hl] at he
    omega
  omega

private theorem U_support (η c : K) (hn : (U s η c).coeff n ≠ 0) :
    n=s ∨ ∃ i < s.log2, n=s+2^i ∨ n=s-2^i := by
  by_contra! he
  apply hn
  rw [U, coeff_add, coeff_C_mul_X_pow, if_neg he.1, zero_add, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨h₁,h₂⟩ := he.2 i (mem_range.mp hi)
  rw [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, if_neg h₁, if_neg h₂, add_zero]

theorem U_bounds (p : Size d s) (η c : K) (hn : (U s η c).coeff n ≠ 0) :
    s/2 ≤ n ∧ n ≤ s+s/2 := by
  rcases U_support η c hn with rfl|⟨i,hi,he⟩
  · omega
  · have hp := half p hi
    rcases he with rfl|rfl
    · exact ⟨(Nat.div_le_self s 2).trans (Nat.le_add_right _ _), Nat.add_le_add_left hp _⟩
    · exact ⟨Nat.le_sub_of_add_le (by omega), (Nat.sub_le _ _).trans (Nat.le_add_right _ _)⟩

theorem U_quarter (p : Size d s) (η c : K) :
    (U s η c).coeff (s+s/4) = 1 := by
  have hd := p.hd
  have hs := p.hs
  obtain ⟨hk,_,hq⟩ := log_facts p
  rw [U, coeff_add, coeff_C_mul_X_pow, if_neg (by omega), zero_add, finsetSum_coeff,
    Finset.sum_eq_single_of_mem (s.log2-2) (mem_range.mpr (by omega))]
  · rw [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, hq, if_pos rfl, if_neg (by omega), add_zero]
  · intro i _ hi
    have hne : s+s/4 ≠ s+2^i := fun he => hi (only_quarter p (by omega) (by omega))
    have hle := Nat.sub_le s (2^i)
    rw [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, if_neg hne, if_neg (by omega), add_zero]

/-- An exponent in the trace support that can translate a low residue
into the selected interval must be the single positive quarter power. -/
private theorem align (p : Size d s) (hi : s/2 ≤ i) (hi' : i ≤ s+s/2)
    (hj : j%s < 2*d+2) (hn : n%s < 2*d+2) (he : i+j = n+s/4) :
    s+s/8 < i ∧ i < s+s/2 := by
  have hd := p.hd
  have hs := p.hs
  have hm : (i+j%s)%s = (n%s+s/4)%s := by
    rw [Nat.add_mod_mod, Nat.mod_add_mod, he]
  rw [Nat.mod_eq_of_lt (show n%s+s/4 < s by omega)] at hm
  by_cases h : i+j%s < s
  · rw [Nat.mod_eq_of_lt h] at hm
    omega
  rw [Nat.mod_eq_sub_mod (show s ≤ i+j%s by omega),
    Nat.mod_eq_of_lt (show i+j%s-s < s by omega)] at hm
  omega

private theorem spike_only (p : Size d s) (η c : K) (hi : (U s η c).coeff i ≠ 0)
    (hj : j%s < 2*d+2) (hn : n%s < 2*d+2) (he : i+j = n+s/4) : i=s+s/4 := by
  obtain ⟨hl,hu⟩ := U_bounds p η c hi
  obtain ⟨h₁,h₂⟩ := align p hl hu hj hn he
  rcases U_support η c hi with h|⟨k,_,h|h⟩
  · omega
  · have hk : k=s.log2-2 := only_quarter p (by omega) (by omega)
    rw [h,hk,(log_facts p).2.2]
  · have := Nat.sub_le s (2^k)
    omega

theorem shifted_W (hA : W s (2*d+2) A) : W s (2*d+2) (X^s * A) := by
  intro n hn
  rw [coeff_X_pow_mul'] at hn
  split at hn
  · rename_i h
    have he := hA _ hn
    rwa [Nat.mod_eq_sub_mod h]
  · exact (hn rfl).elim

private theorem shifted_out (p : Size d s) (hB : W s (2*d+2) B)
    (hn : n%s < 2*d+2) : (X^s * B).coeff (n+s/4) = 0 := by
  by_contra hx
  have hm := shifted_W hB _ hx
  have hd := p.hd
  have hs := p.hs
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show n%s+s/4 < s by omega)] at hm
  omega

private theorem selected (p : Size d s) (η c : K) (hA : W s (2*d+2) A)
    (hn : n%s < 2*d+2) :
    (U s η c * A).coeff (n+s/4) = (X^s * A).coeff n := by
  calc
    _ = (X^(s+s/4) * A).coeff (n+s/4) := by
      rw [coeff_mul, coeff_mul]
      apply sum_congr rfl
      rintro ⟨i,j⟩ hij
      change (U s η c).coeff i * A.coeff j = (X^(s+s/4)).coeff i * A.coeff j
      by_cases hj : A.coeff j = 0
      · rw [hj, mul_zero, mul_zero]
      have he : i+j = n+s/4 := mem_antidiagonal.mp hij
      by_cases hi : i = s+s/4
      · rw [hi, U_quarter p, coeff_X_pow, if_pos rfl]
      have h₀ : (U s η c).coeff i = 0 :=
        by_contra fun hh => hi (spike_only p η c hh (hA j hj) hn he)
      rw [h₀, coeff_X_pow, if_neg hi]
    _ = _ := by
      rw [pow_add, mul_comm (X^s), mul_assoc, coeff_X_pow_mul]

end Projection

open Projection

/-- On a trace combination the projection recovers exactly the
shifted first polynomial. -/
theorem Qproj_trace (p : Size d s) (η c : K) (hA : W s (2*d+2) A)
    (hB : W s (2*d+2) B) :
    Qproj d s (U s η c * A + X^s * B) = X^s * A := by
  ext n
  rw [Qproj_coeff]
  split
  · rename_i hn
    rw [coeff_add, selected p η c hA hn, shifted_out p hB hn, add_zero]
  · rename_i hn
    exact (not_ne_iff.mp (fun he => hn (shifted_W hA n he))).symm

theorem Dproj_trace (p : Size d s) (η c : K) (hA : W s (2*d+2) A)
    (hB : W s (2*d+2) B) :
    Dproj d s η c (U s η c * A + X^s * B) = X^s * (X^s * B) := by
  rw [Dproj, Qproj_trace p η c hA hB]
  ring

theorem Dproj_W (p : Size d s) (η c : K) (hA : W s (2*d+2) A)
    (hB : W s (2*d+2) B) :
    W s (2*d+2) (Dproj d s η c (U s η c * A + X^s * B)) := by
  rw [Dproj_trace p η c hA hB]
  exact shifted_W (shifted_W hB)

/-- Conversely every polynomial passing the coefficient test decomposes
after multiplying once by X^s. -/
theorem Dproj_decompose (η c : K) (hZ : W s (2*d+2) (Dproj d s η c Z)) :
    ∃ A B : K[X], W s (2*d+2) A ∧ W s (2*d+2) B ∧ X^s * Z = U s η c * A + B := by
  exact ⟨_, _, Qproj_W d s Z, hZ, by rw [Dproj, add_sub_cancel]⟩

theorem Dproj_moves (p : Size d s) (η c : K) (Z : K[X]) (n : ℕ)
    (hn : (Dproj d s η c Z).coeff n ≠ 0) :
    ∃ i, Z.coeff i ≠ 0 ∧ i+s/4 ≤ n ∧ n ≤ i+5*s/4 := by
  rw [Dproj, coeff_sub] at hn
  by_cases hl : (X^s * Z).coeff n = 0
  · have hr : (U s η c * Qproj d s Z).coeff n ≠ 0 := by
      intro h
      exact hn (by rw [hl,h,sub_zero])
    rw [coeff_mul] at hr
    obtain ⟨⟨i,j⟩,hij,hne⟩ := exists_ne_zero_of_sum_ne_zero hr
    have he : i+j=n := mem_antidiagonal.mp hij
    obtain ⟨h₁,h₂⟩ := U_bounds p η c (n := i) (left_ne_zero_of_mul hne)
    have hdiv : 4 ∣ s := by
      obtain ⟨hk,hs,_⟩ := log_facts p
      exact hs ▸ (show 4 ∣ 2^s.log2 from Nat.pow_dvd_pow 2 hk)
    exact ⟨j+s/4,Qproj_input d s Z j (right_ne_zero_of_mul hne),by omega,by omega⟩
  rw [coeff_X_pow_mul'] at hl
  split at hl
  · exact ⟨n-s,hl,by omega,by omega⟩
  · exact (hl rfl).elim

end BinaryTwo
