import DLog.BallWindowBounds
import DLog.SharpProducts

/-!
# Counting the ordinary Gaussian products in a ball task

The first block contributes one common interpolation index. The Cartesian
count uses only the filter digits, with the joint precision budget charged
once. The final bounds use the actual auxiliary prime of the request.
-/

namespace DLog.BallWindow

open Finset
open DLog.BallPhase (Task)
open DLog.BallSearch (axes)
open DLog.Cost (scale)

variable {n d b J p : ℕ} {g h : (ZMod p)ˣ} {T : Task}

/-- The average precision on the filter side is at most a constant times
the balancing scale. This estimate only needs the lower digit constraint. -/
theorem precision_budget (hn : 2 ≤ n) (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hbn : b ≤ 10 * n) :
    64 * b + d * Box.basePrecision b ≤ d * (2048 * scale n) := by
  have hlog := Nat.mul_le_mul_left d
    (SharpProducts.ladder_log hn (show b ≤ 32 * n by omega))
  have hs := SharpProducts.n_le_mul_scale hlo
  have hl := Nat.mul_le_mul_left d (Cost.clog_add_one_le_scale hn)
  have hd : d ≤ d * scale n := Nat.le_mul_of_pos_right _ (by unfold scale; omega)
  rw [Box.basePrecision]
  linarith only [hlog, hs, hl, hd, hbn, Nat.zero_le (d * scale n)]

/-- Cartesian cardinality for one ladder vector, before summing over
the retained vectors. -/
theorem fixed_products_le (hn : 2 ≤ n) (hd : 0 < d) (hlo : n ≤ d ^ 2 * Nat.clog 2 n)
    (hb : 4 ≤ b) (hbn : b ≤ 10 * n) (L : Fin d → ℕ)
    (hL : ∀ i, L i ≤ 2 ^ (n ⌈/⌉ d)) (k : Sparse.Index d J) (hk : k ∈ Box.retained d b J) :
    (Fintype.piFinset fun i => Box.axis b (L i) (k i)).card ≤
      (2 ^ 21 * scale n ^ 2) ^ d := by
  have hprod := SharpProducts.prod_le_of_sum_le hd (fun i => Box.precision b (k i))
    ((SharpProducts.precision_sum k hk).trans (precision_budget hn hlo hbn))
  have hl (i : Fin d) : L i ≤ 2 ^ scale n :=
    (hL i).trans (Nat.pow_le_pow_right (by decide) (SharpProducts.digit_bits_le_scale hd hlo))
  rw [Fintype.card_piFinset]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
    SharpProducts.axis_card hn hb (by omega) (Box.precision_upper k hk i) (hl i)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ hprod).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

theorem products_le (hn : 2 ≤ n) (hd : 0 < d) (hlo : n ≤ d ^ 2 * Nat.clog 2 n)
    (hb : 4 ≤ b) (hbn : b ≤ 10 * n) (L : Fin d → ℕ)
    (hL : ∀ i, L i ≤ 2 ^ (n ⌈/⌉ d)) :
    (RationalProducts.products b (Nat.clog 2 (b + 1)) L).card ≤
      (2 ^ 24 * scale n ^ 2 * Nat.clog 2 n) ^ d := by
  rw [RationalProducts.products_eq, Box.products, card_sigma]
  refine (sum_le_card_nsmul _ _ _ (fixed_products_le hn hd hlo hb hbn L hL)).trans ?_
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (SharpProducts.retained_card hn (by omega) d)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

theorem Requested.digits (ht : Requested g h d T) : T.d = d := by
  obtain ⟨Q, hQ, r, _, j, _, t, _, rfl⟩ := ht
  exact hQ.digits_eq

theorem Requested.length_le (ht : Requested g h d T) (i : Fin T.d) :
    T.L i ≤ 2 ^ (Nat.clog 2 p ⌈/⌉ T.d) := by
  obtain ⟨Q, _, r, _, j, _, t, _, rfl⟩ := ht
  change DigitPhase.sideLength Q.Y (p - 1) j i ≤ Q.Y
  unfold DigitPhase.sideLength
  split_ifs
  · exact le_rfl
  · exact (FiniteField.digit_lt Q.y_pos _ _).le
  · exact Q.y_pos

/-- A product indexes one rational lattice query at each interpolation node. -/
theorem Requested.product_count [Fact p.Prime] (ht : Requested g h d T)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (hlo : Nat.clog 2 p ≤ d ^ 2 * Nat.clog 2 (Nat.clog 2 p)) :
    (BallTheta.products T).card ≤
      (2 ^ 24 * scale (Nat.clog 2 p) ^ 2 * Nat.clog 2 (Nat.clog 2 p)) ^ d := by
  have hn := le_trans (by decide : 2 ≤ 9) ht.bits_lower
  have hgood := ht.good hd hdn
  have he := products_le hn (ht.digits.symm ▸ hd) (ht.digits.symm ▸ hlo)
    hgood.bits4 (ht.bits_le hd hdn) T.L ht.length_le
  simpa only [ht.digits] using (show (BallTheta.products T).card ≤
    (2 ^ 24 * scale (Nat.clog 2 p) ^ 2 * Nat.clog 2 (Nat.clog 2 p)) ^ T.d from he)

theorem Requested.ball_products_le [Fact p.Prime]
    (ht : Requested g h (BallLimit.digits (Nat.clog 2 p)) T) :
    (BallTheta.products T).card ≤ BallLimit.products (Nat.clog 2 p) (2 ^ 24) 1 := by
  rw [BallLimit.products, SharpLimits.factor, pow_one]
  exact ht.product_count (BallFourier.ball_digits_pos p) (ball_digits_le p)
    (Cost.dimension_square_bounds (le_trans (by decide) ht.bits_lower)
      (by decide : 3 ≤ 4) (by decide)).1

/-- The indexed calls for one positive transform task. A single lattice value
supplies both rational components. -/
abbrev Slot (T : Task) := BallInterpolation.Index T.N × ↥(BallTheta.products T)

theorem slot_card (T : Task) :
    Fintype.card (Slot T) = (T.N + 1) * (BallTheta.products T).card := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

theorem Requested.nodes_outer (ht : Requested g h d T) :
    T.N + 1 ≤ 2 ^ (4 * axes (Nat.clog 2 p)) := by
  refine le_trans (b := 2 ^ (3 * axes (Nat.clog 2 p) + 1)) ?_ ?_
  · have hn := ht.radius_le
    have hp : 0 < 2 ^ (3 * axes (Nat.clog 2 p)) := by positivity
    rw [pow_succ]
    omega
  · exact Nat.pow_le_pow_right (by decide) (by have := BallSearch.axes_pos (Nat.clog 2 p); omega)

/-- The shell count is external to the exponent depending on filter digits. -/
theorem Requested.slots_le [Fact p.Prime]
    (ht : Requested g h (BallLimit.digits (Nat.clog 2 p)) T) :
    Fintype.card (Slot T) ≤
      2 ^ (4 * axes (Nat.clog 2 p)) * BallLimit.products (Nat.clog 2 p) (2 ^ 24) 1 := by
  rw [slot_card]
  exact Nat.mul_le_mul ht.nodes_outer ht.ball_products_le

end DLog.BallWindow
