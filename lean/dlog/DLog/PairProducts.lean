import DLog.PairLimit
import DLog.SharpProducts

/-!
# Counting the exponential products in paired quadrature

A local choice consists of the coarse term or a finer level and an endpoint.
A retained vector of quadrature levels uses one coordinate for each pair.
Each increment expands either the current rule or its predecessor, with
the first increment using only the current rule. All three signs, all
subintervals and all midpoint positions are counted with multiplicity.
The dependent type `Term` indexes these choices before cancellation.
-/

namespace DLog.PairProducts

open Finset Filter DLog.Cost
open DLog.PairLimit (digits)
open DLog.BallLimit (radix)

variable {b d n r p L j : ℕ}

/-! ## The parameters and finite index type -/

def bitSize (n r : ℕ) : ℕ := n + Nat.clog 2 r

def m (b : ℕ) : ℕ := 32 * (b + 1)

def lam (b d : ℕ) : ℕ := b + d * Nat.clog 2 (m b)

def cutoff (b d : ℕ) : ℕ := 2 ^ 20 * lam b d

/-- The least dyadic scale with square at least `m b`. -/
def A (b : ℕ) : ℕ := 2 ^ ((Nat.clog 2 (m b) + 1) / 2)

theorem A_spec (b : ℕ) : m b ≤ A b ^ 2 ∧ ∀ e : ℕ, m b ≤ ((2 : ℕ) ^ e) ^ 2 → A b ≤ 2 ^ e := by
  constructor
  · rw [A, ← pow_mul, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    omega
  · intro e he
    rw [← pow_mul, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at he
    exact Nat.pow_le_pow_right (by decide) (by omega)

def levels (b L : ℕ) : ℕ := Nat.clog 2 (2 * A b * L)

def precision (j : ℕ) : ℕ := 64 * 2 ^ j

def cost (j : ℕ) : ℕ := if j = 0 then 0 else precision j

def previous (j : ℕ) : ℕ := if j = 0 then 0 else precision (j - 1)

def nodeCount (j : ℕ) : ℕ := 8 * 2 ^ 14 * (precision j + previous j)

def depth (b d : ℕ) : ℕ := Nat.clog 2 (cutoff b d)

abbrev Index (b d : ℕ) := Fin (d / 2) → Fin (depth b d + 1)

def retained (b d : ℕ) : Finset (Index b d) :=
  univ.filter fun k => ∑ i, cost (k i) ≤ cutoff b d

/-- A finite level range suffices even if one starts with unbounded indices. -/
theorem cost_le_depth (hc : cost j ≤ cutoff b d) : j ≤ depth b d := by
  by_cases h : j = 0
  · exact h.le.trans (Nat.zero_le _)
  rw [cost, if_neg h, precision] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans hc).trans
      (Nat.le_pow_clog (by decide) _))

theorem retained_iff (k : Fin (d / 2) → ℕ) :
    (∑ i, cost (k i)) ≤ cutoff b d ↔
      ∃ l ∈ retained b d, ∀ i, (l i).val = k i := by
  constructor
  · intro hk
    have hl (i : Fin (d / 2)) : k i < depth b d + 1 :=
      Nat.lt_succ_of_le (cost_le_depth
        ((single_le_sum (f := fun a => cost (k a)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hk))
    exact ⟨fun i => ⟨k i, hl i⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, fun i => rfl⟩
  · rintro ⟨l, hl, he⟩
    simpa only [he] using (mem_filter.mp hl).2

/-- The free coarse choice and the two signed endpoints at each finer scale. -/
abbrev Axis (b L : ℕ) := Option (Bool × Fin (levels b L))

abbrev GroupIndex (b : ℕ) (L : Fin d → ℕ) := (i : Fin d) → Axis b (L i)

/-- Two endpoint signs and one sine sign, followed by a subinterval
and a midpoint from the current or the preceding quadrature rule. -/
abbrev Node (j : ℕ) :=
  (Bool × Bool × Bool) × Fin (2 ^ 14) × (Fin (precision j) ⊕ Fin (previous j))

abbrev QuadIndex (b d : ℕ) :=
  (k : ↥(retained b d)) × ((i : Fin (d / 2)) → Node (k.val i))

abbrev Term (b : ℕ) (L : Fin d → ℕ) := GroupIndex b L × QuadIndex b d

def groupCount (b : ℕ) (L : Fin d → ℕ) : ℕ := ∏ i, (1 + 2 * levels b (L i))

def fixedCount (k : Index b d) : ℕ := ∏ i, nodeCount (k i)

def quadCount (b d : ℕ) : ℕ := ∑ k ∈ retained b d, fixedCount k

def count (b : ℕ) (L : Fin d → ℕ) : ℕ := groupCount b L * quadCount b d

theorem card_axis (b L : ℕ) : Fintype.card (Axis b L) = 1 + 2 * levels b L := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_comm]

theorem card_group (b : ℕ) (L : Fin d → ℕ) : Fintype.card (GroupIndex b L) = groupCount b L := by
  simp only [GroupIndex, Fintype.card_pi, card_axis, groupCount]

theorem card_node (j : ℕ) : Fintype.card (Node j) = nodeCount j := by
  simp only [Node, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    nodeCount]
  ring

theorem card_quad (b d : ℕ) : Fintype.card (QuadIndex b d) = quadCount b d := by
  rw [Fintype.card_sigma, quadCount,
    sum_subtype _ (p := fun k => k ∈ retained b d) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun k _ => by simp only [Fintype.card_pi, card_node, fixedCount]

theorem card_term (b : ℕ) (L : Fin d → ℕ) : Fintype.card (Term b L) = count b L := by
  rw [Fintype.card_prod, card_group, card_quad, count]

/-! ## Scale and precision bounds -/

theorem digit_lower (hn : 2 ≤ n) :
    n ≤ digits n ^ 2 * Nat.clog 2 n :=
  (dimension_square_bounds hn (le_refl 3) (by decide)).1.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (PairLimit.digits_round n).1 2))

theorem digit_bits (hn : 2 ≤ n) : n ⌈/⌉ digits n ≤ scale n :=
  SharpProducts.digit_bits_le_scale
    ((dimension_bounds hn 3).1.trans_le (PairLimit.digits_round n).1) (digit_lower hn)

theorem digit_log (hn : 2 ≤ n) : digits n * Nat.clog 2 n ≤ 4 * n := by
  let e := Nat.clog 2 n
  have he : e ≤ n := (clog_bounds hn).2
  have hu := (dimension_square_bounds hn (le_refl 3) (by decide)).2
  have h : dimension n 3 * e ≤ 3 * n := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ = dimension n 3 ^ 2 * e * e := by ring
      _ ≤ (8 * n) * n := Nat.mul_le_mul hu he
      _ ≤ _ := by nlinarith
  calc
    _ ≤ (dimension n 3 + 1) * e := Nat.mul_le_mul_right _ (PairLimit.digits_round n).2
    _ ≤ _ := by rw [add_mul, one_mul]; omega

theorem m_log (hn : 2 ≤ n) (hb : b ≤ 32 * n) :
    Nat.clog 2 (m b) ≤ Nat.clog 2 n + 11 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, show (2 : ℕ) ^ 11 = 2048 by decide]
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  unfold m
  omega

theorem lam_le (hn : 9 ≤ n) (hb : b ≤ 32 * n) :
    lam b (digits n) ≤ 47 * n := by
  have h2 : 2 ≤ n := by omega
  have h := Nat.mul_le_mul_left (digits n) (m_log h2 hb)
  rw [mul_add] at h
  have hd := (PairLimit.digits_bounds hn).2
  have he := digit_log h2
  unfold lam
  omega

theorem cutoff_le (hn : 9 ≤ n) (hb : b ≤ 32 * n) :
    cutoff b (digits n) ≤ 2 ^ 26 * n := by
  have h := lam_le hn hb
  unfold cutoff
  omega

theorem depth_le (hn : 9 ≤ n) (hb : b ≤ 32 * n) :
    depth b (digits n) + 1 ≤ 32 * Nat.clog 2 n := by
  have h : depth b (digits n) ≤ 26 + Nat.clog 2 n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact (cutoff_le hn hb).trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  have := (clog_bounds (by omega : 2 ≤ n)).1
  omega

theorem axis_le (hn : 2 ≤ n) (hb : b ≤ 32 * n) (hL : L ≤ radix n (digits n)) :
    1 + 2 * levels b L ≤ 16 * scale n := by
  let e := (Nat.clog 2 (m b) + 1) / 2
  have hL' : L ≤ 2 ^ scale n :=
    hL.trans (Nat.pow_le_pow_right (by decide) (digit_bits hn))
  have h : levels b L ≤ 1 + e + scale n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul_left _ hL'
  have hm := m_log hn hb
  have hs := clog_add_one_le_scale hn
  have hpos := (clog_bounds hn).1
  unfold e at h
  omega

theorem group_le (hn : 2 ≤ n) (hb : b ≤ 32 * n)
    (L : Fin (digits n) → ℕ) (hL : ∀ i, L i ≤ radix n (digits n)) :
    groupCount b L ≤ (16 * scale n) ^ digits n := by
  simpa only [groupCount, card_univ, Fintype.card_fin] using
    prod_le_pow_card univ (fun i => 1 + 2 * levels b (L i)) (16 * scale n)
      (fun i _ => axis_le hn hb (hL i))

/-! ## The retained levels share a single precision budget -/

theorem retained_card (hn : 9 ≤ n) (hb : b ≤ 32 * n) :
    (retained b (digits n)).card ≤ (32 * Nat.clog 2 n) ^ (digits n / 2) := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_left (depth_le hn hb) _

theorem precision_sum (k : Index b d) (hk : k ∈ retained b d) :
    ∑ i, precision (k i) ≤ cutoff b d + 64 * (d / 2) := by
  have h (j : ℕ) : precision j ≤ cost j + 64 := by
    by_cases hj : j = 0
    · simp [hj, precision, cost]
    · rw [cost, if_neg hj]; exact Nat.le_add_right _ _
  refine (sum_le_sum (s := univ) (fun i _ => h (k i))).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm _ 64]
  exact Nat.add_le_add_right (mem_filter.mp hk).2 _

theorem average_precision (hn : 9 ≤ n) (hb : b ≤ 32 * n) :
    cutoff b (digits n) + 64 * (digits n / 2) ≤ (digits n / 2) * (2 ^ 28 * scale n) := by
  let h := digits n / 2
  have hn' : n ≤ 2 * (h * scale n) := by
    rw [← mul_assoc, show 2 * h = digits n from PairLimit.digits_twice n]
    exact SharpProducts.n_le_mul_scale (digit_lower (by omega))
  have hs : 0 < scale n := by unfold scale; omega
  have hh : h ≤ h * scale n := Nat.le_mul_of_pos_right _ hs
  have hcut := cutoff_le hn hb
  rw [mul_left_comm (digits n / 2)]
  change cutoff b (digits n) + 64 * h ≤ 2 ^ 28 * (h * scale n)
  omega

theorem node_le (j : ℕ) : nodeCount j ≤ 2 ^ 18 * precision j := by
  have hp : previous j ≤ precision j := by
    unfold previous
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le j 1))
  unfold nodeCount
  omega

theorem fixed_le (hn : 9 ≤ n) (hb : b ≤ 32 * n)
    (k : Index b (digits n)) (hk : k ∈ retained b (digits n)) :
    fixedCount k ≤ (2 ^ 46 * scale n) ^ (digits n / 2) := by
  have hd := (PairLimit.digits_bounds hn).1
  have hm := SharpProducts.prod_le_of_sum_le (by omega : 0 < digits n / 2)
    (fun i => precision (k i)) ((precision_sum k hk).trans (average_precision hn hb))
  unfold fixedCount
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => node_le (k i))).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ hm).trans_eq ?_
  rw [← mul_pow, ← mul_assoc, ← pow_add]

theorem quad_le (hn : 9 ≤ n) (hb : b ≤ 32 * n) :
    quadCount b (digits n) ≤ (2 ^ 51 * scale n * Nat.clog 2 n) ^ (digits n / 2) := by
  refine (sum_le_card_nsmul _ _ _ (fixed_le hn hb)).trans ?_
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (retained_card hn hb)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- Concrete bound for one box and one auxiliary frequency. This counts
each exponential before summing coefficients, including repetitions. -/
theorem count_le (hn : 9 ≤ n) (hb : b ≤ 32 * n)
    (L : Fin (digits n) → ℕ) (hL : ∀ i, L i ≤ radix n (digits n)) :
    count b L ≤ PairLimit.products n (2 ^ 59) 1 := by
  refine PairLimit.groups_le_products (A := 16) (B := 2 ^ 51) (i := 0) (j := 1) ?_ ?_
  · simpa only [pow_zero, mul_one] using group_le (by omega : 2 ≤ n) hb L hL
  · simpa only [pow_one] using quad_le hn hb

theorem card_term_le (hn : 9 ≤ n) (hb : b ≤ 32 * n)
    (L : Fin (digits n) → ℕ) (hL : ∀ i, L i ≤ radix n (digits n)) :
    Fintype.card (Term b L) ≤
      (2 ^ 59 * scale n ^ 3 * Nat.clog 2 n) ^ (digits n / 2) := by
  rw [card_term]
  simpa only [PairLimit.products, SharpLimits.factor, pow_one] using count_le hn hb L hL

/-- The final cost implication for a given bit size and one box. -/
theorem of_le_run (C c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p)
      (b t : ℕ) (L : Fin (digits (Nat.clog 2 p)) → ℕ),
      b ≤ 32 * Nat.clog 2 p →
      (∀ i, L i ≤ radix (Nat.clog 2 p) (digits (Nat.clog 2 p))) →
      t ≤ PairLimit.charge p C c (count b L) (BallSearch.run g h f).1 →
      (t : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 9,
    PairLimit.of_le_run C c (2 ^ 59) 1 hε] with p hn hp
  exact fun g h f _ t L hb hL ht => hp g h f _ t (count_le hn hb L hL) ht

end DLog.PairProducts
