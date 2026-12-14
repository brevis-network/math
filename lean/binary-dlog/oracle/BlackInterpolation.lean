import BlackDefs

/-!
# Interpolation on a binary Frobenius orbit

Squaring the coefficients rotates the summands of the interpolation
polynomial. Evaluation at the first conjugate leaves just its summand.
No finiteness assumption on the ambient field is needed.
-/

namespace BlackDLP

open Polynomial

variable {K : Type} [Field K] {g h c : K} {d : ℕ}

private def rotate (d i : ℕ) : ℕ := if i + 1 = d then 0 else i + 1

private theorem rotate_bij (d : ℕ) :
    Set.BijOn (rotate d) ↑(Finset.range d) ↑(Finset.range d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, rotate] at *
    split <;> omega
  · intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range, rotate] at *
    split_ifs at he <;> omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    by_cases h : j = 0
    · refine ⟨d - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [rotate, if_pos (by omega), h]
    · refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [rotate, if_neg (by omega), Nat.sub_add_cancel (by omega)]

private theorem numerator_degree (g c : K) (hd : 0 < d) :
    (numerator g c d).natDegree < d := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hd (show 0 < 1 by decide))
  unfold numerator
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp [Finset.card_erase_of_mem hi]

variable [CharP K 2]

private theorem orb_rotate (hc : orb c d = c) (i : ℕ) :
    frobenius K 2 (orb c i) = orb c (rotate d i) := by
  have hs : frobenius K 2 (orb c i) = orb c (i + 1) := by
    rw [frobenius_def, orb, orb, pow_succ (2 : ℕ), pow_mul]
  rw [hs, rotate]
  split
  · rename_i he
    rw [he, hc]
    simp [orb]
  · rfl

private theorem numerator_fixed (hg : orb g d = g) (hc : orb c d = c) :
    (numerator g c d).map (frobenius K 2) = numerator g c d := by
  rw [numerator, Polynomial.map_sum]
  have hb := rotate_bij d
  refine Finset.sum_nbij (rotate d) (fun _ hi => hb.mapsTo hi) hb.injOn hb.surjOn ?_
  intro i hi
  rw [Polynomial.map_mul, map_C, orb_rotate hc i, Polynomial.map_prod]
  apply congrArg (C (orb c (rotate d i)) * ·)
  have he : Set.BijOn (rotate d) ↑((Finset.range d).erase i)
      ↑((Finset.range d).erase (rotate d i)) := by
    rw [Finset.coe_erase, Finset.coe_erase]
    exact hb.sdiff_singleton hi
  refine Finset.prod_nbij (rotate d) (fun _ hj => he.mapsTo hj) he.injOn he.surjOn ?_
  intro j _
  rw [Polynomial.map_add, map_X, map_C, orb_rotate hg j]

private theorem weight_fixed (hg : orb g d = g) : orb (weight g d) d = weight g d := by
  unfold orb at *
  rw [weight, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_pow_char_pow, hg, orb, pow_right_comm, hg]

private theorem scale_fixed (hg : orb g d = g) (hh : orb h d = h) :
    orb (scale g h d) d = scale g h d := by
  have hw := weight_fixed hg
  unfold orb at *
  rw [scale, mul_pow, hh, pow_right_comm, hw]

private theorem weight_ne_zero (o : Orbit g d) : weight g d ≠ 0 := by
  unfold weight
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi he
  have := Finset.mem_range.mp hi
  exact o.first (i+1) (Nat.succ_pos _) (by omega) (CharTwo.add_eq_zero.mp he).symm

private theorem scale_mul_weight (o : Orbit g d) (h : K) :
    scale g h d * weight g d = h := by
  have hq := Nat.one_lt_pow o.pos.ne' (by decide : 1 < (2 : ℕ))
  have hw := weight_fixed o.back
  unfold orb at hw
  rw [scale, mul_assoc]
  suffices weight g d ^ (2 ^ d - 2) * weight g d = 1 by rw [this, mul_one]
  apply mul_right_cancel₀ (weight_ne_zero o)
  rw [← pow_succ, ← pow_succ, show 2 ^ d - 2 + 1 + 1 = 2 ^ d by omega, hw, one_mul]

private theorem numerator_eval (hd : 0 < d) (g c : K) :
    (numerator g c d).eval g = c * weight g d := by
  have hz : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
  rw [numerator, eval_finsetSum, Finset.sum_eq_single_of_mem 0 hz]
  · simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X, show orb c 0 = c by simp [orb]]
    apply congrArg (c * ·)
    unfold weight
    refine Finset.prod_nbij' (fun i => i-1) (fun i => i+1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Finset.mem_range, Finset.mem_erase]
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi
      rw [Nat.sub_add_cancel (by omega)]
  · intro i _ hi
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, hz⟩),
      mul_zero]
    simp [orb, CharTwo.add_self_eq_zero]

/-- Binary coefficients recover the prescribed value at the first conjugate. -/
theorem interpolation (o : Orbit g d) (hh : orb h d = h) :
    let p := numerator g (scale g h d) d
    Binary p ∧ p.natDegree < d ∧ p.eval g = h := by
  refine ⟨?_, numerator_degree _ _ o.pos, (numerator_eval o.pos _ _).trans (scale_mul_weight o h)⟩
  intro i
  apply eq_zero_or_one_of_sq_eq_self
  rw [← frobenius_def, ← coeff_map, numerator_fixed o.back (scale_fixed o.back hh)]

end BlackDLP
