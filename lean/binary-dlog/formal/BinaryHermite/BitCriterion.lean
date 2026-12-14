import BinaryHermite.Bit
import BinaryHermite.Blocks

/-!
# Equivalent tests for the sparse residue subspace

A coefficient support condition, a truncated expansion into polynomials
in `X^Q`, and simultaneous vanishing of binary Hasse derivatives give
the same space. No bound on the degree of the polynomial is needed.
-/

namespace BinaryHermite

open Polynomial Finset

variable {K : Type*} [Field K] {P : K[X]} {Q h : ℕ}

/-- All high residue blocks are zero. -/
theorem W.block_zero (hP : W Q h P) (hQ : 0 < Q) {i : ℕ} (hi : h ≤ i) (hiQ : i < Q) :
    block Q i P = 0 := by
  ext k
  rw [coeff_zero,block_coeff hQ]
  by_contra hn
  have ht := hP _ hn
  rw [Nat.mul_comm k Q,Nat.mul_add_mod,Nat.mod_eq_of_lt hiQ] at ht
  exact hi.not_gt ht

/-- A sparse polynomial is already the sum of its low blocks. -/
theorem W.decompose (hP : W Q h P) (hQ : 0 < Q) (hle : h ≤ Q) :
    P = ∑ i ∈ range h, expand K Q (block Q i P) * X^i := by
  refine (block_decomp hQ P).trans (Finset.sum_subset (range_mono hle) ?_).symm
  intro i hi hn
  rw [hP.block_zero hQ (not_lt.mp (mt mem_range.mpr hn)) (mem_range.mp hi),map_zero,zero_mul]

theorem W.of_expansion (hQ : 0 < Q) (hle : h ≤ Q) (f : ℕ → K[X])
    (hf : P = ∑ i ∈ range h, expand K Q (f i) * X^i) : W Q h P := by
  intro n hn
  by_contra! hhigh
  apply hn
  rw [hf,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [coeff_mul_X_pow']
  split
  · next hin =>
    have hnd : ¬ Q ∣ n-i := by
      rintro ⟨k,hk⟩
      rw [show n = Q*k + i by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i<Q)] at hhigh
      omega
    rw [coeff_expand hQ, if_neg hnd]
  · rfl

theorem W.iff_expansion (hQ : 0 < Q) (hle : h ≤ Q) :
    W Q h P ↔ ∃ f : ℕ → K[X], P = ∑ i ∈ range h, expand K Q (f i) * X^i :=
  ⟨fun hp => ⟨fun i => block Q i P, hp.decompose hQ hle⟩,
    fun ⟨f,hf⟩ => W.of_expansion hQ hle f hf⟩

private theorem next_dvd (hQ : ∃ k : ℕ, Q=2^k) {i : ℕ} (hi : 2^i < Q) :
    2*2^i ∣ Q := by
  obtain ⟨k,rfl⟩ := hQ
  rw [← pow_succ']
  exact Nat.pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi)

variable [CharP K 2]

/-- Each Hasse derivative whose order is a forbidden bit vanishes. -/
theorem W.hasse (hP : W Q h P) (hQ : ∃ k : ℕ, Q=2^k)
    (i : ℕ) (hi : h ≤ 2^i) (hiQ : 2^i < Q) : hasseDeriv (2^i) P = 0 := by
  ext n
  rw [hasseDeriv_coeff,coeff_zero]
  by_cases hn : P.coeff (n+2^i) = 0
  · rw [hn,mul_zero]
  have hlow := hP _ hn
  have ht : (n+2^i) % (2*2^i) < 2^i := by
    rw [← Nat.mod_mod_of_dvd (n+2^i) (next_dvd hQ hiQ),
      Nat.mod_eq_of_lt (by omega : (n+2^i)%Q < 2*2^i)]
    exact hlow.trans_le hi
  rw [choose_bit K _ ⟨i,rfl⟩,if_pos ht,zero_mul]

/-- A forbidden residue has a highest occupied bit. Its Hasse
derivative has a nonzero coefficient and therefore detects the residue. -/
theorem W.of_hasse (hQ : ∃ k : ℕ, Q=2^k) (hh : ∃ k : ℕ, h=2^k)
    (hv : ∀ i : ℕ, h ≤ 2^i → 2^i < Q → hasseDeriv (2^i) P = 0) :
    W Q h P := by
  intro n hn
  by_contra! hm
  obtain ⟨k,hk⟩ := hh
  have hpos : 0 < n%Q := lt_of_lt_of_le (by rw [hk]; positivity) hm
  have hq : 0 < Q := by obtain ⟨j,rfl⟩ := hQ; positivity
  let i := (n%Q).log2
  have hi : h ≤ 2^i := by
    rw [hk]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_log2 hpos.ne').mpr (hk ▸ hm)
  have hm₁ : 2^i ≤ n%Q := Nat.log2_self_le hpos.ne'
  have hm₂ : n%Q < 2*2^i := by rw [← pow_succ']; exact Nat.lt_log2_self
  have hiQ := lt_of_le_of_lt hm₁ (Nat.mod_lt _ hq)
  have hbit : ¬n % (2*2^i) < 2^i := by
    rw [← Nat.mod_mod_of_dvd n (next_dvd hQ hiQ), Nat.mod_eq_of_lt hm₂]
    exact hm₁.not_gt
  have he := congrArg (fun f : K[X] => f.coeff (n-2^i)) (hv i hi hiQ)
  change (hasseDeriv (2^i) P).coeff (n-2^i) = (0:K[X]).coeff _ at he
  rw [hasseDeriv_coeff,Nat.sub_add_cancel (hm₁.trans (Nat.mod_le _ _)),
    choose_bit K _ ⟨i,rfl⟩,if_neg hbit,one_mul,coeff_zero] at he
  exact hn he

theorem W.iff_hasse (hQ : ∃ k : ℕ, Q=2^k) (hh : ∃ k : ℕ, h=2^k) :
    W Q h P ↔ ∀ i : ℕ, h ≤ 2^i → 2^i < Q → hasseDeriv (2^i) P = 0 :=
  ⟨fun hp => hp.hasse hQ, W.of_hasse hQ hh⟩

end BinaryHermite
