import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Existence of the finite field models and norm tables

We distinguish a statement of existence from construction of a logarithm
table in polynomial time. A generator of the full auxiliary field is used
only as a mathematical witness. No factorization of its order is assumed.
-/

namespace BinaryLog.Model

/-- A generator of all the nonzero elements, with its exact order. -/
theorem exists_full_generator (K : Type*) [Field K] [Finite K] :
    ∃ α : K, α ≠ 0 ∧ orderOf α = Nat.card K - 1 ∧
      ∀ y : K, y ≠ 0 → ∃ e : ℕ, α ^ e = y := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, g.ne_zero, ?_, ?_⟩
  · rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  · intro y hy
    obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
    change g ^ e = Units.mk0 y hy at he
    refine ⟨e, ?_⟩
    rw [← Units.val_pow_eq_pow_val, he]
    rfl

theorem exists_embedding (n k d : ℕ) (hk : 0 < k) (hd : 3 ≤ d) (hdvd : n ∣ k*d)
    {L : Type*} [Field L] [CharP L 2] [Fintype L] (hcard : Fintype.card L = 2^n) :
    Nonempty (L →+* GaloisField 2 (k*d)) := by
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  have hr : Module.finrank (ZMod 2) L = n := Nat.pow_right_injective (a := 2) (by decide)
    ((FiniteField.pow_finrank_eq_card 2 L).trans hcard)
  have hv : Module.finrank (ZMod 2) L ∣ Module.finrank (ZMod 2) (GaloisField 2 (k*d)) := by
    rw [hr, GaloisField.finrank 2 (Nat.mul_pos hk (by omega)).ne']
    exact hdvd
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hv
  exact ⟨f.toRingHom⟩

theorem exists_sample_embedding (k d : ℕ) (hk : 0 < k) (hd : 3 ≤ d) (heven : Even d) :
    Nonempty (GaloisField 2 (k*2) →+* GaloisField 2 (k*d)) := by
  let _ : Fintype (GaloisField 2 (k*2)) := Fintype.ofFinite _
  apply exists_embedding (k*2) k d hk hd (Nat.mul_dvd_mul_left k (even_iff_two_dvd.mp heven))
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (by omega)]

private theorem exponent_lt {q d : ℕ} (hq : 1 < q) (hd : 3 ≤ d) (i : Fin d) :
    q ^ i.val < q ^ d - 1 := by
  have hi : q ^ i.val ≤ q ^ (d-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 < q^(d-1) := Nat.one_lt_pow (by omega) hq
  have hmul : q^(d-1) * 2 ≤ q^d := by
    calc
      _ ≤ q^(d-1) * q := Nat.mul_le_mul_left _ hq
      _ = q^d := by rw [← pow_succ, show d-1+1 = d by omega]
  omega

theorem generator_orbit {K : Type*} [Field K] {q d : ℕ} {α : K}
    (hq : 1 < q) (hd : 3 ≤ d) (ho : orderOf α = q^d-1) :
    Function.Injective (fun i : Fin d => α ^ (q^i.val)) := by
  have his (i : Fin d) : q^i.val ∈ Set.Iio (orderOf α) := by
    rw [Set.mem_Iio, ho]
    exact exponent_lt hq hd i
  intro i j he
  exact Fin.ext (Nat.pow_right_injective hq (pow_injOn_Iio_orderOf (his i) (his j) he))

theorem exists_model (k d : ℕ) (hk : 0 < k) (hd : 3 ≤ d) (heven : Even d) :
    ∃ _e : GaloisField 2 (k*2) →+* GaloisField 2 (k*d),
    ∃ α : GaloisField 2 (k*d),
      Function.Injective (fun i : Fin d => α ^ ((2^k)^i.val)) ∧ α ^ ((2^k)^d) = α := by
  obtain ⟨e⟩ := exists_sample_embedding k d hk hd heven
  obtain ⟨α, _, hα, _⟩ := exists_full_generator (GaloisField 2 (k*d))
  have hc : Nat.card (GaloisField 2 (k*d)) = (2^k)^d := by
    rw [GaloisField.card 2 _ (Nat.mul_pos hk (by omega)).ne', pow_mul]
  rw [hc] at hα
  refine ⟨e, α, generator_orbit (Nat.one_lt_pow hk.ne' (by decide)) hd hα, ?_⟩
  let _ : Fintype (GaloisField 2 (k*d)) := Fintype.ofFinite _
  rw [← hc, Nat.card_eq_fintype_card, FiniteField.pow_card]

section Norm

variable {K I : Type*} [Field K] [Fintype K] {N B L : ℕ}

omit [Fintype K] in
private theorem nonzero_of_pow {x : K} {n : ℕ} (hn : 0 < n) (h : x^n = 1) : x ≠ 0 := by
  intro hz
  rw [hz, zero_pow hn.ne'] at h
  exact zero_ne_one h

/-- The table uses a single element of exact order `L`. The projection
`z ↦ z^B` maps onto its subgroup. Every element satisfying `z^L = 1` has a
unique index in the interval `[0,L)`. -/
theorem exists_norm_logs_generator (a : I → K) (hcard : Fintype.card K = N+1)
    (hBL : B*L = N) (ha : ∀ i, a i ^ N = 1) :
    ∃ γ : K, ∃ logs : I → ℕ, orderOf γ = L ∧ (∀ i, γ ^ logs i = a i ^ B) ∧
      (∀ i, logs i < L) ∧ ∀ z : K, z^L = 1 → ∃! t : Fin L, γ ^ t.val = z := by
  have hn : 0 < N := by
    have h := Fintype.one_lt_card (α := K)
    omega
  have hpos : 0 < B * L := hBL.symm ▸ hn
  have hb := Nat.pos_of_mul_pos_right hpos
  have hl := Nat.pos_of_mul_pos_left hpos
  obtain ⟨α, _, hα, hgen⟩ := exists_full_generator K
  rw [Nat.card_eq_fintype_card, hcard, Nat.add_sub_cancel, ← hBL] at hα
  let γ := α ^ B
  have hγ : orderOf γ = L := by
    rw [show γ = α ^ B by rfl, orderOf_pow_of_dvd hb.ne' (hα.symm ▸ dvd_mul_right _ _),
      hα, Nat.mul_div_cancel_left _ hb]
  have reduce (e : ℕ) : γ ^ (e % L) = γ ^ e := by
    rw [← hγ]
    exact pow_mod_orderOf _ _
  have hlogs (i : I) : ∃ t : ℕ, γ ^ t = a i ^ B ∧ t < L := by
    obtain ⟨e, he⟩ := hgen (a i) (nonzero_of_pow hn (ha i))
    refine ⟨e % L, ?_, Nat.mod_lt e hl⟩
    rw [reduce e, ← he, show γ = α ^ B by rfl, ← pow_mul, ← pow_mul, Nat.mul_comm B e]
  refine ⟨γ, fun i => (hlogs i).choose, hγ, fun i => (hlogs i).choose_spec.1,
    fun i => (hlogs i).choose_spec.2, ?_⟩
  intro z hz
  obtain ⟨e, he⟩ := hgen z (nonzero_of_pow hl hz)
  have hdiv : B * L ∣ e * L := by
    rw [← hα, orderOf_dvd_iff_pow_eq_one, pow_mul, he]
    exact hz
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hl hdiv
  have hpow : γ ^ (b % L) = z := by
    rw [reduce, show γ = α ^ B by rfl, ← pow_mul]
    exact he
  refine ⟨⟨b % L, Nat.mod_lt b hl⟩, hpow, ?_⟩
  intro t ht
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := γ)
  · rw [Set.mem_Iio, hγ]
    exact t.isLt
  · rw [Set.mem_Iio, hγ]
    exact Nat.mod_lt b hl
  · exact ht.trans hpow.symm

theorem exists_norm_logs (a : I → K) (hcard : Fintype.card K = N+1)
    (hBL : B*L = N) (ha : ∀ i, a i ^ N = 1) :
    ∃ γ : K, ∃ logs : I → ℕ,
      γ ^ L = 1 ∧ (∀ i, γ ^ logs i = a i ^ B) ∧ ∀ i, logs i < L := by
  obtain ⟨γ, f, hγ, hf, hb, _⟩ := exists_norm_logs_generator a hcard hBL ha
  exact ⟨γ, f, hγ ▸ pow_orderOf_eq_one γ, hf, hb⟩

end Norm

end BinaryLog.Model
