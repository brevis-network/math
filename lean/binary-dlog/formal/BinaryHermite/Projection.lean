import BinaryHermite.Basic
import BinaryHermite.Blocks
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# From local divisibility to recovery of the Hermite polynomial

At each selected root the factor in J accounts for `Q - y i / r`
copies of its local parameter. The simple product F accounts for one
more copy. All remaining copies divide every coefficient block. The
substitution X ↦ X^r pulls these copies back to the original variable.
When the assertion holds at every root, removing the common product
leaves degree at most `2*d*r`, so the evaluations determine the result.
-/

noncomputable section

namespace BinaryHermite.Projection

open Polynomial Finset

variable {K : Type*} [Field K] {d r Q h : ℕ}

theorem factor_ne (β : K) : factor β ≠ 0 := by
  intro he
  have hv := congrArg (eval (0 : K)) he
  simp [factor] at hv

theorem factor_coprime_X (β : K) : IsCoprime (factor β) X := by
  refine ⟨1, -C β, ?_⟩
  rw [factor]
  ring

theorem factor_coprime {β γ : K} (hb : β ≠ γ) : IsCoprime (factor β) (factor γ) := by
  refine ⟨C ((γ-β)⁻¹) * C γ, -C ((γ-β)⁻¹) * C β, ?_⟩
  calc
    _ = C ((γ-β)⁻¹) * C (γ-β) := by rw [map_sub, factor, factor]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hb.symm), map_one]

theorem factor_root {β : K} (hb : β ≠ 0) :
    factor β = C β * (X - C (-β⁻¹)) := by
  rw [factor, map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_inv_cancel₀ hb, map_one, add_comm]

theorem factor_dvd_root {β : K} (hb : β ≠ 0) : factor β ∣ X - C (-β⁻¹) := by
  refine ⟨C β⁻¹, ?_⟩
  rw [factor_root hb, mul_right_comm, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]

/-- Cancel the indicated exponent in one factor of a product. All
other factors are coprime and hence irrelevant to this root. -/
theorem strip_powers (b : Fin d → K) (y : Fin d → ℕ) (hiB : Function.Injective b)
    (i : Fin d) {n : ℕ} {P : K[X]} (hp : factor (b i) ^ n ∣ powers b y * P) :
    factor (b i) ^ (n-y i) ∣ P := by
  by_cases hm : y i ≤ n
  · let Z := ∏ j ∈ univ.erase i, factor (b j) ^ y j
    have he : factor (b i) ^ y i * Z = powers b y :=
      mul_prod_erase univ (fun j => factor (b j) ^ y j) (mem_univ i)
    have hcop : IsCoprime (factor (b i) ^ (n-y i)) Z := by
      apply IsCoprime.prod_right
      intro j hj
      exact (factor_coprime (hiB.ne (mem_erase.mp hj).1.symm)).pow
    apply hcop.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero (y i) (factor_ne (b i)))).mp
    rw [← pow_add, Nat.add_sub_of_le hm, ← mul_assoc, he]
    exact hp
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hm)]

/-- Strip the complementary powers in J, the monomial, and the simple
product. The natural subtraction covers the two small digits 0 and 1. -/
theorem strip_block (b : Fin d → K) (a : Fin d → ℕ) (hiB : Function.Injective b)
    (i : Fin d) (ha : a i ≤ Q) {k : ℕ} {P : K[X]}
    (hp : factor (b i)^Q ∣ powers b (fun j => Q-a j) * (X^k * (F b * P))) :
    factor (b i)^(a i-1) ∣ P := by
  have h₁ := strip_powers b (fun j => Q-a j) hiB i hp
  rw [Nat.sub_sub_self ha] at h₁
  have h₂ := (factor_coprime_X (b i)).pow.dvd_of_dvd_mul_left h₁
  rw [show F b = powers b (fun _ => 1) by simp [F, powers]] at h₂
  exact strip_powers b (fun _ => 1) hiB i h₂

/-- The required initial multiplicity at the root is already supplied
by the corresponding factor of J. -/
theorem j_dvd (p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hb₀ : ∀ i, b i ≠ 0) (i : Fin d) (hi : y i/r ≤ Q-13*h) :
    (X - C (-(b i^r)⁻¹))^(13*h) ∣
      powers (fun j => b j^r) (fun j => Q-y j/r) := by
  have hle : 13*h ≤ Q-y i/r := by
    have := p.hQ
    have := p.high
    omega
  have hf : X - C (-(b i^r)⁻¹) ∣ factor (b i^r) := by
    rw [factor_root (pow_ne_zero _ (hb₀ i))]
    exact dvd_mul_left _ _
  exact (pow_dvd_pow_of_dvd hf (13*h)).trans ((pow_dvd_pow _ hle).trans
    (dvd_prod_of_mem (fun j => factor (b j^r) ^ (Q-y j/r)) (mem_univ i)))

section Binary

variable [CharP K 2]

theorem power_injective (p : Size d r Q h) (b : Fin d → K) (hiB : Function.Injective b) :
    Function.Injective (fun i => b i^r) := by
  obtain ⟨k, hk⟩ := p.rpow
  intro i j hij
  apply hiB
  apply (iterateFrobenius K 2 k).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, ← hk]
  exact hij

theorem expand_factor (p : Size d r Q h) (β : K) :
    expand K r (factor (β^r)) = factor β ^ r := by
  obtain ⟨k, hk⟩ := p.rpow
  rw [factor, factor, map_add, map_one, map_mul, expand_C, expand_X, hk,
    add_pow_char_pow, one_pow, mul_pow, C_pow]

/-- The local assertion for an individual high digit. No small-digit
condition is imposed on any other index. -/
theorem project (p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hb₀ : ∀ i, b i ≠ 0) (hiB : Function.Injective b) (P : K[X])
    (i : Fin d) (hi : y i/r ≤ Q-13*h)
    (hdiv : ∀ u < r, (X - C (-(b i^r)⁻¹))^Q ∣
      powers (fun j => b j^r) (fun j => Q-y j/r) *
        (X^(Q+r*Q/4+1) * (F (fun j => b j^r) * block r u P))) :
    factor (b i) ^ (r*(y i/r - 1)) ∣ P := by
  have hr : 0 < r := by have := p.hd; have := p.hr; omega
  have hblocks (u : ℕ) (hu : u < r) : factor (b i^r)^(y i/r-1) ∣ block r u P := by
    have hx := (pow_dvd_pow_of_dvd (factor_dvd_root (pow_ne_zero r (hb₀ i))) Q).trans
      (hdiv u hu)
    exact strip_block (fun j => b j^r) (fun j => y j/r) (power_injective p b hiB)
      i (hi.trans (Nat.sub_le _ _)) hx
  have hp := block_dvd hr hblocks
  rwa [map_pow, expand_factor p, ← pow_mul] at hp

end Binary

/-- Simultaneous divisibilities combine because distinct linear factors
are coprime, even after taking arbitrary powers. -/
theorem powers_dvd (b : Fin d → K) (t : Fin d → ℕ) (hiB : Function.Injective b)
    {P : K[X]} (hd : ∀ i, factor (b i) ^ t i ∣ P) : powers b t ∣ P := by
  apply Fintype.prod_dvd_of_coprime _ hd
  intro i j hij
  exact (factor_coprime (hiB.ne hij)).pow

theorem powers_nonzero (b : Fin d → K) (t : Fin d → ℕ) : powers b t ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factor_ne (b i))

theorem powers_eval_ne (b : Fin d → K) (t : Fin d → ℕ) {z : K}
    (hn : ∀ i, (factor (b i)).eval z ≠ 0) : (powers b t).eval z ≠ 0 := by
  rw [powers, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [eval_pow]
  exact pow_ne_zero _ (hn i)

theorem powers_remove (b : Fin d → K) (y t : Fin d → ℕ) (ht : ∀ i, t i ≤ y i) (c : K) :
    actual b y c = powers b t * actual b (fun i => y i - t i) c := by
  unfold actual powers
  rw [mul_left_comm (∏ i, factor (b i) ^ t i), ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.add_sub_of_le (ht i)]

/-- After deleting the prescribed powers, each exponent has fewer than
two full blocks left, regardless of its original size. -/
theorem remainder_bound (hr : 0 < r) (n : ℕ) :
    r*(n/r - 1) ≤ n ∧ n - r*(n/r - 1) < 2*r := by
  rw [Nat.mul_sub, Nat.mul_one]
  have he := Nat.div_add_mod n r
  have hm := Nat.mod_lt n hr
  omega

theorem remainder_degree (hr : 0 < r) (b : Fin d → K) (y : Fin d → ℕ) (c : K) :
    (actual b (fun i => y i - r*(y i/r-1)) c).natDegree ≤ 2*d*r := by
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, 2*r := by
      apply sum_le_sum
      intro i _
      have hf : (factor (b i)).natDegree ≤ 1 := by
        unfold factor
        exact (natDegree_add_le _ _).trans
          (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      rw [natDegree_pow]
      exact (Nat.mul_le_mul_left _ hf).trans
        (by rw [Nat.mul_one]; exact (remainder_bound hr (y i)).2.le)
    _ = 2*d*r := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring

/-- Interpolation after removing a common factor. The reference
coefficient may even vanish, and the candidate may be zero. -/
theorem cancel_interpolate (Ω : Finset K) (P B V : K[X])
    (hb : B ≠ 0) (hd : B ∣ P) (hv : V.natDegree < Ω.card)
    (hn : ∀ z ∈ Ω, B.eval z ≠ 0)
    (he : ∀ z ∈ Ω, P.eval z = (B*V).eval z)
    (hdeg : P.natDegree ≤ (B*V).natDegree) : P = B*V := by
  obtain ⟨L, rfl⟩ := hd
  have hl : L.natDegree ≤ V.natDegree := by
    by_cases h₀ : L = 0
    · simp [h₀]
    rw [natDegree_mul hb h₀] at hdeg
    exact Nat.le_of_add_le_add_left (hdeg.trans natDegree_mul_le)
  have hLV : L = V := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ Ω _ ((max_eq_right hl).symm ▸ hv)
    intro z hz
    have h := he z hz
    rw [eval_mul, eval_mul] at h
    exact mul_left_cancel₀ (hn z hz) h
  rw [hLV]

/-- Once all roots have supplied their factors, the tabulated values
force equality of the whole polynomials. -/
theorem unique (p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hiB : Function.Injective b) (c : K) (P : K[X]) (Ω : Finset K)
    (hsize : 2*d*r < Ω.card)
    (hn : ∀ z ∈ Ω, ∀ i, (factor (b i)).eval z ≠ 0)
    (he : ∀ z ∈ Ω, P.eval z = (actual b y c).eval z)
    (hdeg : P.natDegree ≤ (actual b y c).natDegree)
    (hdiv : ∀ i, factor (b i) ^ (r*(y i/r-1)) ∣ P) :
    P = actual b y c := by
  have hr : 0 < r := by have := p.hd; have := p.hr; omega
  let t := fun i => r*(y i/r-1)
  have ht (i) : t i ≤ y i := (remainder_bound hr (y i)).1
  rw [powers_remove b y t ht c] at he hdeg ⊢
  exact cancel_interpolate Ω _ _ _ (powers_nonzero b t) (powers_dvd b t hiB hdiv)
    ((remainder_degree hr b y c).trans_lt hsize)
    (fun z hz => powers_eval_ne b t (hn z hz)) he hdeg

/-- The combined local-to-global conclusion, under the multiplicity
estimate for each block and each root. -/
theorem recover [CharP K 2] (p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hb₀ : ∀ i, b i ≠ 0) (hiB : Function.Injective b) (c : K) (P : K[X]) (Ω : Finset K)
    (hsize : 2*d*r < Ω.card) (hn : ∀ z ∈ Ω, ∀ i, (factor (b i)).eval z ≠ 0)
    (he : ∀ z ∈ Ω, P.eval z = (actual b y c).eval z)
    (hdeg : P.natDegree ≤ (actual b y c).natDegree)
    (hi : ∀ i, y i/r ≤ Q-13*h)
    (hdiv : ∀ i, ∀ u < r, (X - C (-(b i^r)⁻¹))^Q ∣
      powers (fun j => b j^r) (fun j => Q-y j/r) *
        (X^(Q+r*Q/4+1) * (F (fun j => b j^r) * block r u P))) :
    P = actual b y c :=
  unique p b y hiB c P Ω hsize hn he hdeg (fun i => project p b y hb₀ hiB P i (hi i) (hdiv i))

end BinaryHermite.Projection
