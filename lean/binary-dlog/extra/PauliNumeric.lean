import PauliBasic

/-!
# Choosing the number of complete rotations

The geometric sum accounts for losses within and across rotations.
We choose the stopping point by bracketing the desired real root between
successive dyadic scales. This includes a run of zero rotations.
-/

namespace Pauli

private theorem rotation_sum {a : ℕ} (ha : 4 ≤ a) (m : ℕ) :
    ((2 : ℝ)^a - 1) * (∑ i ∈ Finset.range m, ((2 : ℝ)^(a-2))^i) ≤
      5 * ((2 : ℝ)^(a-2))^m := by
  let b := (2 : ℝ)^(a-2)
  have hb : 4 ≤ b := by
    calc
      (4 : ℝ) = 2^2 := by norm_num
      _ ≤ b := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (2 : ℝ)^a = b * 4 := by
    calc
      (2 : ℝ)^a = 2^(a-2+2) := by rw [Nat.sub_add_cancel (show 2 ≤ a by omega)]
      _ = b * 4 := by rw [pow_add]; norm_num [b]
  calc
    _ ≤ 5 * (b-1) * (∑ i ∈ Finset.range m, b^i) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 5 * (b^m-1) := by rw [mul_assoc, mul_geom_sum]
    _ ≤ 5 * b^m := by linarith

private theorem dyadic_scale {a : ℕ} (ha : 4 ≤ a) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ m : ℕ, 1 / (2 : ℝ)^m ≤ 2 * q ^ (1 / ((a : ℝ)-1)) ∧
      q * ((2 : ℝ)^(a-2))^m ≤ q ^ (1 / ((a : ℝ)-1)) := by
  let z := q ^ (1 / ((a : ℝ)-1))
  have ha' : 0 < (a : ℝ) - 1 := by
    have : (4 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hq _
  have hz₁ : z ≤ 1 := Real.rpow_le_one hq.le hq₁ (by positivity)
  have hroot : z ^ (a-1) = q := by
    have hcast : (a : ℝ) - 1 = ((a-1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold z
    rw [hcast, one_div]
    exact Real.rpow_inv_natCast_pow hq.le (by omega)
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hz hz₁
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [pow_succ, one_div_pow] at hlo
  rw [one_div_pow] at hhi
  have hm : z * 2^m ≤ 1 := (le_div_iff₀ (by positivity)).mp hhi
  refine ⟨m, ?_, ?_⟩
  · change 1 / (2 : ℝ)^m ≤ 2 * z
    linarith only [hlo]
  · calc
      _ = z * (z * 2^m)^(a-2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m (a-2),
          ← mul_assoc, ← pow_succ', show a-2+1 = a-1 by omega, hroot]
      _ ≤ z := mul_le_of_le_one_right hz.le (pow_le_one₀ (by positivity) hm)

/-- After a suitable whole number of rotations the residual dimension
and accumulated intersection errors together obey the power bound. -/
theorem numeric_bound {a : ℕ} (ha : 4 ≤ a) {r N : ℝ} (hr : 0 ≤ r) (hN : 0 < N)
    (hrN : r ≤ N) :
    ∃ m : ℕ, (a : ℝ) * r / 2^m + ((a : ℝ)-1) / (2*N) * r^2 * ((2 : ℝ)^a-1) *
      (∑ i ∈ Finset.range m, ((2 : ℝ)^(a-2))^i) ≤
      5 * (a : ℝ) * r * (r/N) ^ (1 / ((a : ℝ)-1)) := by
  rcases hr.eq_or_lt with he | hr
  · subst r
    exact ⟨0, by simp⟩
  obtain ⟨m, hlo, hhi⟩ := dyadic_scale ha (div_pos hr hN) ((div_le_one hN).mpr hrN)
  refine ⟨m, ?_⟩
  let z := (r/N) ^ (1 / ((a : ℝ)-1))
  have hz : 0 < z := Real.rpow_pos_of_pos (div_pos hr hN) _
  have ha' : 0 < (a : ℝ) - 1 := by
    have : (4 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have main : (a : ℝ) * r / 2^m ≤ 2 * (a : ℝ) * r * z := by
    calc
      _ = (a : ℝ) * r * (1 / 2^m) := by ring
      _ ≤ (a : ℝ) * r * (2 * z) := mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = _ := by ring
  have loss : ((a : ℝ)-1) / (2*N) * r^2 * ((2 : ℝ)^a-1) *
      (∑ i ∈ Finset.range m, ((2 : ℝ)^(a-2))^i) ≤ 3 * (a : ℝ) * r * z := by
    calc
      _ = ((a : ℝ)-1) / (2*N) * r^2 *
          (((2 : ℝ)^a-1) * (∑ i ∈ Finset.range m, ((2 : ℝ)^(a-2))^i)) := mul_assoc _ _ _
      _ ≤ ((a : ℝ)-1) / (2*N) * r^2 * (5 * ((2 : ℝ)^(a-2))^m) :=
        mul_le_mul_of_nonneg_left (rotation_sum ha m) (by positivity)
      _ = (5/2 : ℝ) * ((a : ℝ)-1) * r * ((r/N) * ((2 : ℝ)^(a-2))^m) := by ring
      _ ≤ (5/2 : ℝ) * ((a : ℝ)-1) * r * z :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ 3 * (a : ℝ) * r * z := by gcongr <;> linarith
  exact (add_le_add main loss).trans_eq (by change _ = 5 * (a : ℝ) * r * z; ring)

end Pauli
