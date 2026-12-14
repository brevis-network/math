import BinaryLog.MaskBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting usable masks by pairwise independence

A direct count using the two moments of the number of bad digits. No
probability space or random choices are needed. The level with modulus
`B` excludes at most `64 * q * B / 225` of the `q²` masks.
-/

namespace BinaryLog.Mask

open Finset

variable {d k q B r : ℕ}

/-- The exceptional part of one digit lies in two intervals. Split the
digit into its quotient by `B` and its distance from the nearer end. -/
private theorem count_bad (hd : 3 ≤ d) (hB : 0 < B) (hqr : q = r * B) :
    (univ.filter (fun z : Fin q => bad d B z.val)).card ≤ 4 * d * r := by
  let f (z : Fin q) : ℕ × ℕ :=
    (z.val / B, if z.val % B < d+3 then z.val % B else d+3 + (B - 1 - z.val % B))
  have hmap : Set.MapsTo f
      ↑(univ.filter (fun z : Fin q => bad d B z.val)) ↑(range r ×ˢ range (2*(d+3))) := by
    intro z hz
    have hv := (mem_filter.mp hz).2
    unfold bad at hv
    have hm := Nat.mod_lt z.val hB
    have hqz : z.val / B < r := (Nat.div_lt_iff_lt_mul hB).mpr (hqr ▸ z.isLt)
    simp only [f, SetLike.mem_coe, mem_product, mem_range]
    split <;> omega
  have hi : Set.InjOn f ↑(univ.filter (fun z : Fin q => bad d B z.val)) := by
    intro x _ y _ he
    have hx := Nat.mod_lt x.val hB
    have hy := Nat.mod_lt y.val hB
    have he1 : x.val / B = y.val / B := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    simp only [f] at he2
    have hm : x.val % B = y.val % B := by split_ifs at he2 <;> omega
    apply Fin.ext
    rw [← Nat.mod_add_div x.val B, ← Nat.mod_add_div y.val B, he1, hm]
  refine (card_le_card_of_injOn f hmap hi).trans ?_
  rw [card_product, card_range, card_range, Nat.mul_comm r]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A fixed translation of the encoded digit is injective. -/
private theorem shift_inj {F : Type*} (enc : F ≃ Fin q) (y : ℕ) :
    Function.Injective (fun c : F => (y + (enc c).val) % q) := by
  intro a b h
  have e : (enc a).val % q = (enc b).val % q := Nat.ModEq.add_left_cancel' y h
  rw [Nat.mod_eq_of_lt (enc a).isLt, Nat.mod_eq_of_lt (enc b).isLt] at e
  exact enc.injective (Fin.ext e)

variable {F : Type*} [Field F] [Fintype F]

private def digit (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    (m : F × F) (i : Fin d) : Fin (2 ^ k) :=
  ⟨(y i + mask enc ξ m i) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

private theorem digit_pair (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    {i j : Fin d} (hne : i ≠ j) :
    Function.Bijective (fun m => (digit enc ξ y m i, digit enc ξ y m j)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, Fintype.card_congr (Equiv.prodCongr enc enc)⟩
  rintro ⟨a, c⟩ ⟨a', c'⟩ h
  have hi : a * ξ i + c = a' * ξ i + c' :=
    shift_inj enc (y i) (congrArg (fun p => p.1.val) h)
  have hj : a * ξ j + c = a' * ξ j + c' :=
    shift_inj enc (y j) (congrArg (fun p => p.2.val) h)
  have ha : a = a' := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (ξ.injective.ne hne))
    rw [mul_sub, mul_sub]
    simpa only [add_sub_add_right_eq_sub] using congrArg₂ (· - ·) hi hj
  subst a'
  rw [add_right_inj] at hi
  rw [hi]

private theorem digit_single (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    (i : Fin d) : Function.Bijective (fun m => (digit enc ξ y m i, enc m.1)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, Fintype.card_congr (Equiv.prodCongr enc enc)⟩
  rintro ⟨a, c⟩ ⟨a', c'⟩ h
  have he : a = a' := enc.injective (congrArg Prod.snd h)
  subst a'
  have hi : a * ξ i + c = a * ξ i + c' :=
    shift_inj enc (y i) (congrArg (fun p => p.1.val) h)
  rw [add_right_inj] at hi
  rw [hi]

private theorem first_moment (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    (z : Fin (2 ^ k) → ℕ) :
    ∑ m, ∑ i, z (digit enc ξ y m i) = 2 ^ k * (d * ∑ x, z x) := by
  rw [sum_comm]
  have hs (i : Fin d) : ∑ m, z (digit enc ξ y m i) = 2 ^ k * ∑ x, z x := by
    let e := Equiv.ofBijective _ (digit_single enc ξ y i)
    rw [Fintype.sum_equiv e (fun m => z (digit enc ξ y m i)) (fun p => z p.1) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_sum]
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

private theorem second_moment (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    (z : Fin (2 ^ k) → ℕ) (hz : ∀ x, z x * z x = z x) :
    ∑ m, (∑ i, z (digit enc ξ y m i)) ^ 2 ≤
      (d * ∑ x, z x) ^ 2 + 2 ^ k * (d * ∑ x, z x) := by
  let s := ∑ x, z x
  let a (m : F × F) (i : Fin d) := z (digit enc ξ y m i)
  have hp (i j : Fin d) :
      ∑ m, a m i * a m j ≤ s ^ 2 + if i = j then 2 ^ k * s else 0 := by
    by_cases hij : i = j
    · subst j
      let e := Equiv.ofBijective _ (digit_single enc ξ y i)
      simp only [a, hz, if_true]
      rw [Fintype.sum_equiv e (fun m => z (digit enc ξ y m i)) (fun p => z p.1) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp only [s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_sum]
      omega
    · let e := Equiv.ofBijective _ (digit_pair enc ξ y hij)
      rw [Fintype.sum_equiv e (fun m => a m i * a m j) (fun p => z p.1 * z p.2) (fun _ => rfl),
        Fintype.sum_prod_type, if_neg hij, add_zero]
      rw [show s ^ 2 = ∑ x, ∑ t, z x * z t by
        rw [pow_two, Fintype.sum_mul_sum]]
  change ∑ m, (∑ i, a m i) ^ 2 ≤ (d * s) ^ 2 + 2 ^ k * (d * s)
  simp_rw [pow_two, Fintype.sum_mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ i, ∑ m, ∑ j, a m i * a m j = ∑ j, ∑ m, a m i * a m j from
    fun _ => sum_comm]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    sum_ite_eq, mem_univ, if_true]
  exact le_of_eq (by ring)

/-- A subtraction-free expansion of `(x - y)^2 ≥ z²`. -/
private theorem sq_bound {x y z : ℕ} (h : y + z ≤ x ∨ x + z ≤ y) :
    z ^ 2 + 2 * y * x ≤ x ^ 2 + y ^ 2 := by
  rcases h with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

private theorem sq_markov {μ : ℕ} (n : ℕ) (hμ : 64 * μ ≤ q * r) :
    (if r ≤ 4 * n then 225 * q ^ 2 * r ^ 2 else 0) + 8192 * μ * q * n ≤
      4096 * q ^ 2 * n ^ 2 + 4096 * μ ^ 2 := by
  split
  next hn =>
    have hb : 64 * μ + 15 * q * r ≤ 64 * q * n := by
      nlinarith [Nat.mul_le_mul_left q hn]
    have hs := sq_bound (Or.inl hb)
    linarith
  next _ =>
    have hb : 64 * μ + 0 ≤ 64 * q * n ∨ 64 * q * n + 0 ≤ 64 * μ := by omega
    have hs := sq_bound hb
    linarith

/-- Chebyshev's inequality with the constants for one level, written
entirely over the natural numbers. -/
private theorem chebyshev {Ω : Type*} [Fintype Ω] (D : Ω → ℕ) {μ : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hqr : q = r * B)
    (hc : Fintype.card Ω = q ^ 2) (hμ : 64 * μ ≤ q * r)
    (h₁ : ∑ m, D m = q * μ) (h₂ : ∑ m, D m ^ 2 ≤ μ ^ 2 + q * μ) :
    225 * (univ.filter (fun m => r ≤ 4 * D m)).card ≤ 64 * q * B := by
  have h := sum_le_sum (s := univ) (fun m _ => sq_markov (D m) hμ)
  rw [sum_add_distrib, ← sum_filter, sum_const, ← mul_sum, h₁,
    sum_add_distrib, ← mul_sum, sum_const, card_univ, hc] at h
  simp only [nsmul_eq_mul, Nat.cast_id] at h
  have hs := (Nat.mul_le_mul_left (4096 * q ^ 2) h₂)
  have hu := Nat.mul_le_mul_left (64 * q ^ 3) hμ
  apply Nat.le_of_mul_le_mul_left (c := q ^ 2 * r ^ 2) _ (by positivity)
  have eq : q ^ 2 * r ^ 2 * (64 * q * B) = 64 * q ^ 4 * r := by
    rw [hqr]
    ring
  rw [eq]
  linarith only [h, hs, hu]

theorem level_bound (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    (hd : 3 ≤ d) (hq : 256 * d ^ 2 ≤ 2 ^ k) (b : ℕ) (hb : b < k) :
    225 * (univ.filter (fun m : F × F =>
      2 ^ (k-b) ≤ 4 * (univ.filter (fun i =>
        bad d (2 ^ b) ((y i + mask enc ξ m i) % 2 ^ k))).card)).card ≤
      64 * 2 ^ k * 2 ^ b := by
  let B := 2 ^ b
  let q := 2 ^ k
  let r := 2 ^ (k-b)
  have hqr : q = r * B := by
    dsimp [q, r, B]
    rw [← pow_add, Nat.sub_add_cancel hb.le]
  let s := (univ.filter (fun z : Fin q => bad d B z.val)).card
  let z (x : Fin q) : ℕ := if bad d B x.val then 1 else 0
  let D (m : F × F) := ∑ i, z (digit enc ξ y m i)
  have hz : ∀ x, z x * z x = z x := by
    intro x
    unfold z
    split <;> simp
  have hs : ∑ x, z x = s := by
    simp only [z, sum_boole, Nat.cast_id, s]
  have hD (m : F × F) :
      (univ.filter (fun i =>
        bad d (2 ^ b) ((y i + mask enc ξ m i) % 2 ^ k))).card = D m := by
    simp only [D, z, digit, sum_boole, Nat.cast_id, B]
  simp_rw [hD]
  have hc : Fintype.card (F × F) = q ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_congr enc, Fintype.card_fin, pow_two]
  have hμ : 64 * (d * s) ≤ q * r := calc
    _ ≤ 64 * (d * (4 * d * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count_bad hd (by unfold B; positivity) hqr))
    _ = 256 * d ^ 2 * r := by ring
    _ ≤ _ := Nat.mul_le_mul_right r hq
  have h₁ := first_moment enc ξ y z
  have h₂ := second_moment enc ξ y z hz
  rw [hs] at h₁ h₂
  exact chebyshev D (by positivity) (by positivity) hqr hc hμ h₁ h₂

private theorem sum_levels (k : ℕ) : (∑ b ∈ range k, 2 ^ b) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

/-- For any initial digit sequence, strictly more than two thirds of
the affine masks satisfy the simultaneous digit safety conditions. -/
theorem covers (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (y : Fin d → ℕ)
    (hd : 3 ≤ d) (hq : 256 * d ^ 2 ≤ 2 ^ k) :
    2 * Fintype.card (F × F) <
    3 * (univ.filter (fun m => Good d k (fun i =>
      (y i + mask enc ξ m i) % 2 ^ k))).card := by
  classical
  let v (m : F × F) (i : Fin d) := (y i + mask enc ξ m i) % 2 ^ k
  let S (b : ℕ) := univ.filter (fun m =>
      2 ^ (k-b) ≤ 4 * (univ.filter (fun i => bad d (2 ^ b) (v m i))).card)
  let g (m : F × F) := Good d k (v m)
  have hsub : univ.filter (fun m => ¬g m) ⊆ (range k).biUnion S := by
    intro m hm
    have hn := (mem_filter.mp hm).2
    unfold g Good at hn
    push Not at hn
    obtain ⟨b, hb, h⟩ := hn
    exact mem_biUnion.mpr ⟨b, mem_range.mpr hb, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hupper : 225 * (univ.filter (fun m => ¬g m)).card ≤
      64 * Fintype.card (F × F) := calc
    _ ≤ 225 * ∑ b ∈ range k, (S b).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ b ∈ range k, 225 * (S b).card := mul_sum _ _ _
    _ ≤ ∑ b ∈ range k, 64 * 2 ^ k * 2 ^ b :=
      sum_le_sum fun b hb => level_bound enc ξ y hd hq b (mem_range.mp hb)
    _ ≤ 64 * 2 ^ k * 2 ^ k := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (by have := sum_levels k; omega)
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_congr enc, Fintype.card_fin, mul_assoc]
  have hsum := card_filter_add_card_filter_not (s := univ) g
  rw [card_univ] at hsum
  have hpos : 0 < Fintype.card (F × F) := Fintype.card_pos
  change 2 * Fintype.card (F × F) < 3 * (univ.filter g).card
  omega

end BinaryLog.Mask
