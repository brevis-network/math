import DLog.FiniteField

/-!
# Decomposition of a digit prefix into disjoint boxes

The box indexed by `k` consists of the digit vectors whose most significant
difference from the upper endpoint occurs at position `k`. We prove coverage
using integer quotients, and use the exact cardinalities to prove equality.
-/

namespace DLog.DigitBoxes

open Finset DLog.FiniteField

variable {d B U V : ℕ}

/-- The first `d` digits, starting with the least significant. -/
def vec (d B i : ℕ) : Fin d → ℕ := fun a => digit B i a.val

/-- Extend a digit vector by zeros to use the natural-number indices of (3). -/
def extend (x : Fin d → ℕ) (a : ℕ) : ℕ := if h : a < d then x ⟨a, h⟩ else 0

@[simp] theorem extend_fin (x : Fin d → ℕ) (a : Fin d) : extend x a.val = x a := by
  simp [extend, a.isLt]

theorem extend_vec {a : ℕ} (ha : a < d) (B i : ℕ) :
    extend (vec d B i) a = digit B i a := by
  simp [extend, ha, vec]

/-- A lower position is free, the first differing position is smaller, and higher
positions are fixed to their values in the endpoint. -/
def side (B U : ℕ) (k a : Fin d) : Finset ℕ :=
  if a < k then range B else if a = k then range (digit B U a.val) else {digit B U a.val}

/-- A Cartesian product of digit intervals, possibly empty. -/
def box (B U : ℕ) (k : Fin d) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (side B U k)

theorem side_interval (hB : 0 < B) (U : ℕ) (k a : Fin d) :
    ∃ l u : ℕ, l ≤ u ∧ u ≤ B ∧ side B U k a = Ico l u := by
  unfold side
  split
  · exact ⟨0, B, Nat.zero_le _, le_rfl, range_eq_Ico B⟩
  · split
    · exact ⟨0, _, Nat.zero_le _, (digit_lt hB U a).le, range_eq_Ico _⟩
    · exact ⟨_, _, Nat.le_succ _, digit_lt hB U a, (Nat.Ico_succ_singleton _).symm⟩

theorem mem_box_iff {k : Fin d} {x : Fin d → ℕ} :
    x ∈ box B U k ↔
      (∀ a < k, x a < B) ∧ x k < digit B U k.val ∧
      (∀ a > k, x a = digit B U a.val) := by
  rw [box, Fintype.mem_piFinset]
  constructor
  · intro hx
    refine ⟨fun a ha => ?_, ?_, fun a ha => ?_⟩
    · simpa [side, ha] using hx a
    · simpa [side] using hx k
    · simpa [side, ha.not_gt, ha.ne'] using hx a
  · rintro ⟨hl, he, hh⟩ a
    rcases lt_trichotomy a k with h | rfl | h
    · simpa [side, h] using hl a h
    · simpa [side] using he
    · simpa [side, h.not_gt, h.ne'] using hh a h

theorem mem_box_lt (hB : 0 < B) {k : Fin d} {x : Fin d → ℕ} (hx : x ∈ box B U k)
    (a : Fin d) : x a < B := by
  obtain ⟨l, u, _, hu, hs⟩ := side_interval hB U k a
  have ha := Fintype.mem_piFinset.mp hx a
  rw [hs] at ha
  exact (mem_Ico.mp ha).2.trans_le hu

theorem boxes_disjoint (B U d : ℕ) :
    (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (box B U) := by
  intro k _ l _ hkl
  rw [Function.onFun, disjoint_left]
  intro x hx hy
  obtain ⟨_, hk, hhigh⟩ := mem_box_iff.mp hx
  obtain ⟨_, hl, hhigh'⟩ := mem_box_iff.mp hy
  rcases hkl.lt_or_gt with h | h
  · exact hl.ne (hhigh l h)
  · exact hk.ne (hhigh' k h)

theorem card_box (B U : ℕ) (k : Fin d) :
    (box B U k).card = digit B U k.val * B ^ k.val := by
  have hcard (a : Fin d) : (side B U k a).card =
      (if a = k then digit B U a.val else 1) * (if a < k then B else 1) := by
    by_cases ha : a < k
    · simp [side, ha, ha.ne]
    · by_cases he : a = k <;> simp [side, ha, he]
  have hI : univ.filter (fun a => a < k) = Iio k := by ext; simp
  rw [box, Fintype.card_piFinset]
  simp_rw [hcard]
  rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ k), ← prod_filter, hI, prod_const,
    Fin.card_Iio]

theorem card_union_boxes (hU : U < B ^ d) :
    ((univ : Finset (Fin d)).biUnion (box B U)).card = U := by
  rw [card_biUnion (boxes_disjoint B U d)]
  simp_rw [card_box]
  exact (Fin.sum_univ_eq_sum_range (fun a => digit B U a * B ^ a) d).trans (digit_expansion hU)

/-- Equality of all digits implies equality on the entire representable range. -/
theorem vec_injOn (hU : U ≤ B ^ d) : Set.InjOn (vec d B) ↑(range U) := by
  intro i hi j hj he
  have hi' := (mem_range.mp hi).trans_le hU
  have hj' := (mem_range.mp hj).trans_le hU
  calc
    i = ∑ a ∈ range d, digit B i a * B ^ a := (digit_expansion hi').symm
    _ = ∑ a ∈ range d, digit B j a * B ^ a := by
      refine sum_congr rfl fun a ha => ?_
      exact congrArg (· * B ^ a) (congrFun he ⟨a, mem_range.mp ha⟩)
    _ = j := digit_expansion hj'

/-- The largest index where the two quotients differ is the first differing
digit when reading from the most significant end. -/
theorem exists_box (hB : 0 < B) (hU : U < B ^ d) {i : ℕ} (hi : i < U) :
    ∃ k : Fin d, vec d B i ∈ box B U k := by
  let P := fun a : ℕ => i / B ^ a < U / B ^ a
  let k := Nat.findGreatest P d
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le d) (by simpa [P] using hi : P 0)
  have hkd : k < d := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P := P) d) ?_
    intro he
    have hd : P d := he ▸ hk
    simp [P, Nat.div_eq_of_lt hU] at hd
  have heq (a : ℕ) (ha : k < a) (had : a ≤ d) : i / B ^ a = U / B ^ a :=
    le_antisymm (Nat.div_le_div_right hi.le)
      (le_of_not_gt (Nat.findGreatest_is_greatest (P := P) ha had))
  refine ⟨⟨k, hkd⟩, mem_box_iff.mpr ⟨fun a _ => digit_lt hB i a, ?_, ?_⟩⟩
  · have hs := heq (k + 1) (Nat.lt_succ_self k) hkd
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hs
    have hi' := Nat.mod_add_div (i / B ^ k) B
    have hU' := Nat.mod_add_div (U / B ^ k) B
    rw [hs] at hi'
    change i / B ^ k < U / B ^ k at hk
    change i / B ^ k % B < U / B ^ k % B
    omega
  · intro a ha
    exact congrArg (· % B) (heq a ha a.isLt.le)

/-- Equality as finite sets, including the case of the empty prefix. -/
theorem prefix_image_boxes (hB : 0 < B) (hU : U < B ^ d) :
    (range U).image (vec d B) = (univ : Finset (Fin d)).biUnion (box B U) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hk⟩ := exists_box hB hU (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨k, mem_univ _, hk⟩
  · rw [card_union_boxes hU, card_image_of_injOn (vec_injOn hU.le), card_range]

theorem box_empty_iff (hB : 0 < B) (U : ℕ) (k : Fin d) :
    box B U k = ∅ ↔ digit B U k.val = 0 := by
  rw [← card_eq_zero, card_box, Nat.mul_eq_zero]
  exact or_iff_left (pow_ne_zero _ hB.ne')

section Sums

variable {α : Type*} [AddCommMonoid α]

/-- The prefix sum splits into at most `d` disjoint Cartesian products. -/
theorem sum_prefix_boxes (hB : 0 < B) (hU : U < B ^ d) (f : (Fin d → ℕ) → α) :
    ∑ i ∈ range U, f (vec d B i) = ∑ k : Fin d, ∑ x ∈ box B U k, f x := by
  rw [← sum_image (f := f) (vec_injOn hU.le), prefix_image_boxes hB hU,
    sum_biUnion (boxes_disjoint B U d)]

/-- Two independent prefixes give at most `d²` boxes of dimension `2d`. -/
theorem sum_prefix_product_boxes (hB : 0 < B) (hU : U < B ^ d) (hV : V < B ^ d)
    (f : (Fin d → ℕ) → (Fin d → ℕ) → α) :
    (∑ i ∈ range U, ∑ j ∈ range V, f (vec d B i) (vec d B j)) =
      ∑ k : Fin d, ∑ l : Fin d, ∑ x ∈ box B U k, ∑ y ∈ box B V l, f x y := by
  rw [sum_prefix_boxes hB hU (fun x => ∑ j ∈ range V, f x (vec d B j))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s := univ) (t := box B U k)]
  exact sum_congr rfl fun x _ => sum_prefix_boxes hB hV (f x)

theorem sum_prefix_boxes_prod (hB : 0 < B) (hU : U < B ^ d) (hV : V < B ^ d)
    (f : (Fin d → ℕ) → (Fin d → ℕ) → α) :
    (∑ i ∈ range U, ∑ j ∈ range V, f (vec d B i) (vec d B j)) =
      ∑ k : Fin d, ∑ l : Fin d, ∑ z ∈ box B U k ×ˢ box B V l, f z.1 z.2 := by
  simp_rw [sum_product']
  exact sum_prefix_product_boxes hB hU hV f

end Sums

/-- Restriction to the first `d` coordinates preserves each summand of (3). -/
theorem liftedTerm_vec {p : ℕ} (g h : (ZMod p)ˣ) (d B i j : ℕ) :
    liftedTerm g h d B (extend (vec d B i)) (extend (vec d B j)) =
      liftedTerm g h d B (digit B i) (digit B j) := by
  unfold liftedTerm
  refine congrArg₂ (· * ·) (prod_congr rfl fun a ha => prod_congr rfl fun b hb => ?_)
    (prod_congr rfl fun b hb => ?_)
  · rw [extend_vec (mem_range.mp ha), extend_vec (mem_range.mp hb)]
  · rw [extend_vec (mem_range.mp hb)]

/-- Exact decomposition of the integer sum in (3), before any modular reduction. -/
theorem liftedSum_boxes {p : ℕ} (g h : (ZMod p)ˣ) (hB : 0 < B)
    (hU : U < B ^ d) (hV : p - 1 < B ^ d) :
    liftedSum g h U d B (digit B) (digit B) =
      ∑ k : Fin d, ∑ l : Fin d, ∑ z ∈ box B U k ×ˢ box B (p - 1) l,
        liftedTerm g h d B (extend z.1) (extend z.2) := by
  rw [← sum_prefix_boxes_prod hB hU hV (fun x y => liftedTerm g h d B (extend x) (extend y))]
  simp only [liftedSum, liftedTerm_vec]

/-- One `2d`-dimensional Cartesian product of the two prefix boxes. -/
def pairBox (B U V : ℕ) (q : Fin d × Fin d) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  box B U q.1 ×ˢ box B V q.2

/-- Keep only the nonempty Cartesian products. -/
def activePairs (d B U V : ℕ) : Finset (Fin d × Fin d) :=
  univ.filter fun q => (pairBox B U V q).Nonempty

theorem card_activePairs_le (d B U V : ℕ) : (activePairs d B U V).card ≤ d ^ 2 := by
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using card_le_univ (activePairs d B U V)

theorem activePairs_disjoint (d B U V : ℕ) :
    (↑(activePairs d B U V) : Set (Fin d × Fin d)).PairwiseDisjoint (pairBox B U V) := by
  intro q _ r _ hqr
  rw [Function.onFun, disjoint_left]
  intro z hz hz'
  obtain ⟨hx, hy⟩ := mem_product.mp hz
  obtain ⟨hx', hy'⟩ := mem_product.mp hz'
  apply hqr
  exact Prod.ext
    ((boxes_disjoint B U d).elim (mem_univ q.1) (mem_univ r.1)
      (fun h => disjoint_left.mp h hx hx'))
    ((boxes_disjoint B V d).elim (mem_univ q.2) (mem_univ r.2)
      (fun h => disjoint_left.mp h hy hy'))

/-- Deleting the empty boxes preserves the sum in any additive commutative monoid. -/
theorem sum_prefix_active_pairs {α : Type*} [AddCommMonoid α] (hB : 0 < B) (hU : U < B ^ d)
    (hV : V < B ^ d) (f : (Fin d → ℕ) → (Fin d → ℕ) → α) :
    (∑ i ∈ range U, ∑ j ∈ range V, f (vec d B i) (vec d B j)) =
      ∑ q ∈ activePairs d B U V, ∑ z ∈ pairBox B U V q, f z.1 z.2 := by
  rw [sum_prefix_boxes_prod hB hU hV f]
  symm
  calc
    _ = ∑ q : Fin d × Fin d, ∑ z ∈ pairBox B U V q, f z.1 z.2 := by
      apply sum_filter_of_ne
      intro q _ hq
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hq
      contradiction
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

/-- In the paper's radix, the integer lift is exactly a sum over the nonempty boxes. -/
theorem radix_liftedSum_active_pairs {p : ℕ} (g h : (ZMod p)ˣ) (hU : U < p) (hd : 0 < d) :
    let b := radix p d
    liftedSum g h U d b (digit b) (digit b) =
      ∑ q ∈ activePairs d b U (p - 1), ∑ z ∈ pairBox b U (p - 1) q,
        liftedTerm g h d b (extend z.1) (extend z.2) := by
  have hb : 0 < radix p d := by unfold radix; positivity
  have hM : p - 1 < p := by omega
  have hcap := radix_covers p hd
  dsimp only
  rw [← sum_prefix_active_pairs hb (hU.trans_le hcap) (hM.trans_le hcap)
    (fun x y => liftedTerm g h d (radix p d) (extend x) (extend y))]
  simp only [liftedSum, liftedTerm_vec]

/-- Every side of a nonempty box is a nonempty interval in `[0,B)`. -/
theorem side_interval_of_mem (hB : 0 < B) {k : Fin d} {x : Fin d → ℕ}
    (hx : x ∈ box B U k) (a : Fin d) :
    ∃ l u : ℕ, l < u ∧ u ≤ B ∧ side B U k a = Ico l u := by
  obtain ⟨l, u, _, hu, he⟩ := side_interval hB U k a
  have ha := Fintype.mem_piFinset.mp hx a
  rw [he, mem_Ico] at ha
  exact ⟨l, u, ha.1.trans_lt ha.2, hu, he⟩

theorem activePairs_side_intervals (hB : 0 < B) {q : Fin d × Fin d}
    (hq : q ∈ activePairs d B U V) (a : Fin d) :
    (∃ l u : ℕ, l < u ∧ u ≤ B ∧ side B U q.1 a = Ico l u) ∧
    (∃ l u : ℕ, l < u ∧ u ≤ B ∧ side B V q.2 a = Ico l u) := by
  obtain ⟨z, hz⟩ := (mem_filter.mp hq).2
  obtain ⟨hx, hy⟩ := mem_product.mp hz
  exact ⟨side_interval_of_mem hB hx a, side_interval_of_mem hB hy a⟩

/-- The disjoint nonempty boxes contain exactly `U * V` digit pairs in total. -/
theorem sum_card_active_pairs (hB : 0 < B) (hU : U < B ^ d) (hV : V < B ^ d) :
    ∑ q ∈ activePairs d B U V, (pairBox B U V q).card = U * V := by
  simpa using (sum_prefix_active_pairs hB hU hV (fun _ _ => (1 : ℕ))).symm

end DLog.DigitBoxes
