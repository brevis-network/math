import ECIdentity.Cone
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Slope partition of the signed Lambert cone

All parameters and comparisons in this file are integral.  The finite
half-plane at scale X uses slope X²/(4K).  The exponent cutoff is expressed
as an upper bound on twice the degree, so there is no rounding at an endpoint.
The cone and its quadratic exponent are the ones in ECIdentity.Cone.
-/

namespace ECIdentity.Sector

open Finset ECIdentity.Cone

def Hzero (ν : ℤ) : ℤ := if 0 ≤ ν then 1 else 0

def Hinfty (k : ℤ) : ℤ := if k < 0 then 1 else 0

/-- Weak inequality at every intermediate slope. -/
def H (K X ν k : ℤ) : ℤ := if X^2*(2*k+1) ≤ 8*K*ν then 1 else 0

def front (K ν k : ℤ) : ℤ := Hzero ν - H K 1 ν k

def between (K X Y ν k : ℤ) : ℤ := H K X ν k - H K Y ν k

def back (K Y ν k : ℤ) : ℤ := H K Y ν k - Hinfty k

theorem endpoints (ν k : ℤ) : Hzero ν - Hinfty k = quadrant ν k := by
  unfold Hzero Hinfty quadrant
  split_ifs <;> omega

/-- This holds even for g = 0, with the middle sum empty. -/
theorem telescope (K B ν k : ℤ) (g : ℕ) :
    front K ν k + (∑ j ∈ range g, between K (B^j) (B^(j+1)) ν k) +
      back K (B^g) ν k = quadrant ν k := by
  unfold front between back
  rw [sum_range_sub' (fun i => H K (B^i) ν k), pow_zero, ← endpoints]
  ring

variable {K B X Y ν k l : ℤ}

lemma threshold_pos (hX : 0 < X) (hk : 0 ≤ k) : 0 < X^2*(2*k+1) :=
  mul_pos (pow_pos hX _) (by omega)

lemma threshold_neg (hX : 0 < X) (hk : k < 0) : X^2*(2*k+1) < 0 :=
  mul_neg_of_pos_of_neg (pow_pos hX _) (by omega)

lemma level_sign (hK : 0 < K) (hX : 0 < X) (ν k : ℤ) :
    (0 ≤ k → Hinfty k ≤ H K X ν k ∧ H K X ν k ≤ Hzero ν) ∧
    (k < 0 → Hzero ν ≤ H K X ν k ∧ H K X ν k ≤ Hinfty k) := by
  have hp : 0 ≤ ν → 0 ≤ 8*K*ν := fun h => mul_nonneg (by omega) h
  have hn : ν < 0 → 8*K*ν < 0 := fun h => mul_neg_of_pos_of_neg (by omega) h
  unfold Hinfty Hzero H
  constructor
  · intro hk
    have := threshold_pos hX hk
    split_ifs <;> omega
  · intro hk
    have := threshold_neg hX hk
    split_ifs <;> omega

/-- Monotonicity reverses between the two halves of the integer k-axis. -/
theorem monotone_levels (hX : 0 < X) (hXY : X ≤ Y) (K ν k : ℤ) :
    (0 ≤ k → H K Y ν k ≤ H K X ν k) ∧
    (k < 0 → H K X ν k ≤ H K Y ν k) := by
  have hsq := (sq_le_sq₀ hX.le (hX.le.trans hXY)).mpr hXY
  unfold H
  constructor
  · intro hk
    have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2*k+1 by omega)
    split_ifs <;> omega
  · intro hk
    have := mul_le_mul_of_nonpos_right hsq (show 2*k+1 ≤ 0 by omega)
    split_ifs <;> omega

/-- A nonzero indicator difference has the original cone sign. -/
theorem front_sign (hK : 0 < K) (hd : front K ν k ≠ 0) :
    front K ν k = quadrant ν k := by
  have hs := level_sign hK (by decide : (0:ℤ) < 1) ν k
  rw [← endpoints]
  unfold front at *
  unfold Hzero Hinfty at *
  split_ifs at * <;> omega

theorem between_sign (hK : 0 < K) (hX : 0 < X) (hXY : X ≤ Y)
    (hd : between K X Y ν k ≠ 0) : between K X Y ν k = quadrant ν k := by
  have hs := level_sign hK hX ν k
  have ht := level_sign hK (hX.trans_le hXY) ν k
  have hm := monotone_levels hX hXY K ν k
  rw [← endpoints]
  unfold between at *
  unfold Hzero Hinfty at *
  split_ifs at * <;> omega

theorem back_sign (hK : 0 < K) (hY : 0 < Y) (hd : back K Y ν k ≠ 0) :
    back K Y ν k = quadrant ν k := by
  have hs := level_sign hK hY ν k
  rw [← endpoints]
  unfold back at *
  unfold Hzero Hinfty at *
  split_ifs at * <;> omega

/-- On the positive ray equality belongs to the sector that starts at
the given slope. On the negative ray it belongs to the sector that ends there. -/
theorem between_exact (hK : 0 < K) (hX : 0 < X) (hXY : X ≤ Y) :
    between K X Y ν k ≠ 0 ↔
      (0 < ν ∧ 0 ≤ k ∧ X^2*(2*k+1) ≤ 8*K*ν ∧ 8*K*ν < Y^2*(2*k+1)) ∨
      (ν < 0 ∧ k < 0 ∧ Y^2*(2*k+1) ≤ 8*K*ν ∧ 8*K*ν < X^2*(2*k+1)) := by
  have hu : ν ≤ 0 → 8*K*ν ≤ 0 := fun h => mul_nonpos_of_nonneg_of_nonpos (by omega) h
  have hv : 0 ≤ ν → 0 ≤ 8*K*ν := fun h => mul_nonneg (by omega) h
  have hh := monotone_levels hX hXY K ν k
  have hp := threshold_pos hX (k := k)
  have hn := threshold_neg hX (k := k)
  unfold between
  unfold H at *
  split_ifs <;> omega

theorem front_exact (hK : 0 < K) :
    front K ν k ≠ 0 ↔
      (0 ≤ ν ∧ 0 ≤ k ∧ 8*K*ν < 2*k+1) ∨
      (ν < 0 ∧ k < 0 ∧ 2*k+1 ≤ 8*K*ν) := by
  have hu : ν < 0 → 8*K*ν < 0 := fun h => mul_neg_of_pos_of_neg (by omega) h
  have hv : 0 ≤ ν → 0 ≤ 8*K*ν := fun h => mul_nonneg (by omega) h
  unfold front Hzero H
  rw [one_pow, one_mul]
  split_ifs <;> omega

theorem back_exact (hK : 0 < K) (hY : 0 < Y) :
    back K Y ν k ≠ 0 ↔
      (0 < ν ∧ 0 ≤ k ∧ Y^2*(2*k+1) ≤ 8*K*ν) ∨
      (ν < 0 ∧ k < 0 ∧ 8*K*ν < Y^2*(2*k+1)) := by
  have hu : ν ≤ 0 → 8*K*ν ≤ 0 := fun h => mul_nonpos_of_nonneg_of_nonpos (by omega) h
  have hv : 0 ≤ ν → 0 ≤ 8*K*ν := fun h => mul_nonneg (by omega) h
  have hp := threshold_pos hY (k := k)
  have hn := threshold_neg hY (k := k)
  unfold back Hinfty H
  split_ifs <;> omega

lemma one_jump (d q : ℤ) (h : d ≠ 0 → d = q) :
    (if d ≠ 0 then (1:ℤ) else 0) * q = d := by
  split
  · next hd => rw [one_mul, h hd]
  · next hd => simp [not_ne_iff.mp hd]

/-- The number of active sectors is precisely one on the cone and zero off it. -/
theorem active_count (hK : 0 < K) (hB : 1 ≤ B) (g : ℕ) (ν k : ℤ) :
    (if front K ν k ≠ 0 then (1:ℤ) else 0) +
      (↑((range g).filter (fun j => between K (B^j) (B^(j+1)) ν k ≠ 0)).card : ℤ) +
      (if back K (B^g) ν k ≠ 0 then (1:ℤ) else 0) =
    if quadrant ν k ≠ 0 then 1 else 0 := by
  have hf := front_sign (ν := ν) (k := k) hK
  have hm (j : ℕ) := between_sign (ν := ν) (k := k) hK
    (pow_pos (show 0 < B by omega) j) (pow_le_pow_right₀ hB (Nat.le_succ j))
  have hl := back_sign (ν := ν) (k := k) hK (pow_pos (show 0 < B by omega) g)
  rw [← sum_boole]
  by_cases hq : quadrant ν k = 0
  · have f : front K ν k = 0 := by
      by_contra h
      exact h ((hf h).trans hq)
    have l : back K (B^g) ν k = 0 := by
      by_contra h
      exact h ((hl h).trans hq)
    have m (j : ℕ) : between K (B^j) (B^(j+1)) ν k = 0 := by
      by_contra h
      exact h ((hm j h).trans hq)
    simp [f, l, m, hq]
  · apply mul_right_cancel₀ hq
    rw [add_mul, add_mul, sum_mul, one_jump _ _ hf, one_jump _ _ hl, if_pos hq, one_mul]
    simp_rw [fun j => one_jump _ _ (hm j)]
    exact telescope K B ν k g


/-! ## Integer estimates for each surviving term -/

/-- Each signed product has nonnegative energy when the difference of
indicators does not vanish. The final term is twice |ν| |k+1/2|. -/
theorem energy (h : quadrant ν k ≠ 0) (l : ℤ) :
    twicePower l ν k = l*(l-1) + ν^2 + |ν| * |2*k+1| := by
  have hp : 0 ≤ ν*(2*k+1) := by
    unfold quadrant at h
    split at h
    · next h' => exact mul_nonneg h'.1 (by omega)
    split at h
    · next h' => exact mul_nonneg_of_nonpos_of_nonpos h'.1.le (by omega)
    exact (h rfl).elim
  rw [← abs_mul, abs_of_nonneg hp, twicePower]
  ring

theorem nonnegative_energy (h : quadrant ν k ≠ 0) (l : ℤ) :
    0 ≤ twicePower l ν k := by
  rw [energy h]
  exact add_nonneg (add_nonneg (Duplication.consecutive_nonnegative l) (sq_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem energy_bounds (h : quadrant ν k ≠ 0) (he : twicePower l ν k ≤ 2*K) :
    l*(l-1) ≤ 2*K ∧ ν^2 ≤ 2*K ∧ |ν| * |2*k+1| ≤ 2*K := by
  rw [energy h] at he
  have hn := Duplication.consecutive_nonnegative l
  have hm := mul_nonneg (abs_nonneg ν) (abs_nonneg (2*k+1))
  have hv := sq_nonneg ν
  omega

/-- The local cutoff follows from a common cutoff on a product, without
any independence assumption on the coordinates. -/
theorem common_cutoff {ι : Type*} (s : Finset ι) (L N R : ι → ℤ)
    (hc : ∀ i ∈ s, quadrant (N i) (R i) ≠ 0)
    (he : ∑ i ∈ s, twicePower (L i) (N i) (R i) ≤ 2*K)
    {i : ι} (hi : i ∈ s) :
    twicePower (L i) (N i) (R i) ≤ 2*K := by
  exact le_trans (single_le_sum (f := fun j => twicePower (L j) (N j) (R j))
    (fun j hj => nonnegative_energy (hc j hj) _) hi) he

/-- For a single theta index, |2l-1|² ≤ 8K+1 and |l|² ≤ 4K. -/
theorem theta_window (hK : 0 < K) (he : l*(l-1) ≤ 2*K) :
    (2*l-1)^2 ≤ 8*K+1 ∧ l^2 ≤ 4*K ∧ (1-l)^2 ≤ 4*K := by
  have bound (x : ℤ) (hx : x*(x-1) ≤ 2*K) : x^2 ≤ 4*K := by
    by_cases h : x = 1
    · rw [h, one_pow]; omega
    rcases lt_or_gt_of_ne h with h | h
    · have h' : x ≤ 0 := by omega
      nlinarith only [hx, h', hK]
    · have h' : 0 ≤ x*(x-2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hx, h']
  refine ⟨?_, bound l he, bound (1-l) ?_⟩ <;> nlinarith only [he]

lemma upper_slope (hK : 0 < K) (hY : 0 < Y)
    (he : |ν| * |2*k+1| ≤ 2*K)
    (hs : 8*K*|ν| ≤ Y^2*|2*k+1|) :
    4*ν^2 ≤ Y^2 ∧ 2*|ν| ≤ Y := by
  have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg ν)
  have h2 := mul_le_mul_of_nonneg_left he (sq_nonneg Y)
  have h3 : (2*|ν|)^2 ≤ Y^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*K by omega)
    nlinarith only [h1, h2]
  exact ⟨by rw [mul_pow, sq_abs] at h3; linarith only [h3],
    (sq_le_sq₀ (by have := abs_nonneg ν; omega) hY.le).mp h3⟩

lemma lower_slope (hK : 0 < K) (hX : 0 < X)
    (he : |ν| * |2*k+1| ≤ 2*K)
    (hs : X^2*|2*k+1| ≤ 8*K*|ν|) :
    (X*(2*k+1))^2 ≤ (4*K)^2 ∧ X*|2*k+1| ≤ 4*K ∧
    2*X*|k| ≤ 4*K + X := by
  have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg (2*k+1))
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 8*K by omega)
  have h3 : (X*|2*k+1|)^2 ≤ (4*K)^2 := by nlinarith only [h1, h2]
  have h4 := (sq_le_sq₀ (mul_nonneg hX.le (abs_nonneg (2*k+1)))
    (show 0 ≤ 4*K by omega)).mp h3
  have h5 : 2*|k| ≤ |2*k+1|+1 := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk, abs_of_nonneg (show 0 ≤ 2*k+1 by omega)]
      omega
    · rw [abs_of_neg hk, abs_of_neg (show 2*k+1 < 0 by omega)]
      omega
  have h6 := mul_le_mul_of_nonneg_left h5 hX.le
  refine ⟨?_, h4, ?_⟩
  · rw [mul_pow, sq_abs] at h3
    rwa [mul_pow]
  · linarith only [h4, h6]

theorem front_necessary (hK : 0 < K) (hd : front K ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) : ν = 0 ∧ 0 ≤ k := by
  have hq : quadrant ν k ≠ 0 := (front_sign hK hd) ▸ hd
  have hm := (energy_bounds hq he).2.2
  have hs : 8*K*|ν| ≤ 1^2*|2*k+1| := by
    rcases (front_exact hK).mp hd with ⟨hν,hk,h⟩ | ⟨hν,hk,h⟩
    · rw [abs_of_nonneg hν, abs_of_nonneg (show 0 ≤ 2*k+1 by omega), one_pow, one_mul]
      exact h.le
    · rw [abs_of_neg hν, abs_of_neg (show 2*k+1 < 0 by omega), one_pow, one_mul, mul_neg]
      omega
  have hv := (upper_slope hK (by decide : (0:ℤ) < 1) hm hs).2
  have hν : ν = 0 := by
    have := le_abs_self ν
    have := neg_le_abs ν
    omega
  exact ⟨hν, by have := (front_exact hK).mp hd; omega⟩

/-- Only the geometric face survives in the first piece. -/
theorem front_cutoff (hK : 0 < K) (he : twicePower l ν k ≤ 2*K) :
    front K ν k = if ν = 0 ∧ 0 ≤ k then 1 else 0 := by
  split
  · next hx =>
      obtain ⟨rfl,hk⟩ := hx
      unfold front Hzero H
      rw [one_pow, one_mul, mul_zero, if_pos (le_refl _), if_neg (by omega), sub_zero]
  · next hx =>
      by_contra h
      exact hx (front_necessary hK h he)

theorem middle_range (hK : 0 < K) (hX : 0 < X) (hXY : X ≤ Y)
    (hd : between K X Y ν k ≠ 0) :
    ν ≠ 0 ∧ X^2*|2*k+1| ≤ 8*K*|ν| ∧ 8*K*|ν| ≤ Y^2*|2*k+1| := by
  rcases (between_exact hK hX hXY).mp hd with ⟨hν,hk,h1,h2⟩ | ⟨hν,hk,h1,h2⟩
  · rw [abs_of_nonneg hν.le, abs_of_nonneg (show 0 ≤ 2*k+1 by omega)]
    exact ⟨hν.ne', h1, h2.le⟩
  · rw [abs_of_neg hν, abs_of_neg (show 2*k+1 < 0 by omega), mul_neg, mul_neg, mul_neg]
    omega

theorem middle_bounds (hK : 0 < K) (hX : 0 < X) (hXY : X ≤ Y)
    (hd : between K X Y ν k ≠ 0) (he : twicePower l ν k ≤ 2*K) :
    ν ≠ 0 ∧ 4*ν^2 ≤ Y^2 ∧ 2*|ν| ≤ Y ∧
    (X*(2*k+1))^2 ≤ (4*K)^2 ∧ X*|2*k+1| ≤ 4*K ∧ 2*X*|k| ≤ 4*K+X := by
  have hq : quadrant ν k ≠ 0 := (between_sign hK hX hXY hd) ▸ hd
  have hm := (energy_bounds hq he).2.2
  obtain ⟨hn,hl,hu⟩ := middle_range hK hX hXY hd
  obtain ⟨h1,h2⟩ := upper_slope hK (hX.trans_le hXY) hm hu
  exact ⟨hn,h1,h2,lower_slope hK hX hm hl⟩

theorem back_bounds (hK : 0 < K) (hY : 0 < Y)
    (hd : back K Y ν k ≠ 0) (he : twicePower l ν k ≤ 2*K) :
    ν ≠ 0 ∧ ν^2 ≤ 2*K ∧
    (Y*(2*k+1))^2 ≤ (4*K)^2 ∧ Y*|2*k+1| ≤ 4*K ∧ 2*Y*|k| ≤ 4*K+Y := by
  have hq : quadrant ν k ≠ 0 := (back_sign hK hY hd) ▸ hd
  obtain ⟨_,hn,hm⟩ := energy_bounds hq he
  have hs : ν ≠ 0 ∧ Y^2*|2*k+1| ≤ 8*K*|ν| := by
    rcases (back_exact hK hY).mp hd with ⟨hν,hk,h⟩ | ⟨hν,hk,h⟩
    · rw [abs_of_nonneg hν.le, abs_of_nonneg (show 0 ≤ 2*k+1 by omega)]
      exact ⟨hν.ne', h⟩
    · rw [abs_of_neg hν, abs_of_neg (show 2*k+1 < 0 by omega), mul_neg, mul_neg]
      omega
  exact ⟨hs.1,hn,lower_slope hK hY hm hs.2⟩


/-- At ν = 0 all intermediate indicators equal the final one. -/
theorem geometric_face (K : ℤ) (hX : 0 < X) (k : ℤ) :
    H K X 0 k = Hinfty k := by
  unfold H Hinfty
  rw [mul_zero]
  have hp := threshold_pos hX (k := k)
  have hn := threshold_neg hX (k := k)
  split_ifs <;> omega

/-- The geometric involution negates L = 2l-1 and fixes w = bl+k. -/
theorem face_reflection (b : ℕ) (l k : ℤ) :
    2*(reflect b (l,k)).1 - 1 = -(2*l-1) ∧
    (b:ℤ)*(reflect b (l,k)).1 + (reflect b (l,k)).2 = (b:ℤ)*l+k := by
  exact ⟨by unfold reflect; simp only; ring, (reflect_properties b (l,k)).2.2.2⟩

/-- For the unpaired boundary only, a stronger |w| ≤ 2K follows from
b² ≤ K. Neither a separate cutoff on k nor a parity convention is used. -/
theorem unpaired_bounds (hK : 0 < K) (hd : front K ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) {b : ℕ} (hb : (b:ℤ)^2 ≤ K)
    (hu : (reflect b (l,k)).2 < 0) :
    ν = 0 ∧ l ≤ 0 ∧ (2*l-1)^2 ≤ 8*K+1 ∧
      (b:ℤ)*l ≤ b*l+k ∧ b*l+k < b*(1-l) ∧ |(b:ℤ)*l+k| ≤ 2*K := by
  obtain ⟨hν,hk⟩ := front_necessary hK hd he
  have hq : quadrant ν k ≠ 0 := (front_sign hK hd) ▸ hd
  have hθ := theta_window hK (energy_bounds hq he).1
  have hl : l ≤ 0 := by
    obtain ⟨j,hj,_⟩ := (residual_iff b l k).mp ⟨hk,hu⟩
    omega
  have hr : (b:ℤ)*l+k < b*(1-l) := by
    change k+(b:ℤ)*(2*l-1) < 0 at hu
    linarith only [hu]
  have hupp : (b:ℤ)*(1-l) ≤ 2*K := by
    refine (sq_le_sq₀ (mul_nonneg (Int.natCast_nonneg b) (by omega))
      (show 0 ≤ 2*K by omega)).mp ?_
    rw [mul_pow, show (2*K)^2 = K*(4*K) by ring]
    exact mul_le_mul hb hθ.2.2 (sq_nonneg _) hK.le
  rw [mul_sub, mul_one] at hupp hr
  refine ⟨hν,hl,hθ.1,by omega,by rwa [mul_sub, mul_one],?_⟩
  rw [abs_le]
  omega

/-- The paper's consecutive scales X = B^j and Y = B^(j+1). -/
theorem geometric_middle (hK : 0 < K) (hB : 1 ≤ B) {j : ℕ}
    (hd : between K (B^j) (B^(j+1)) ν k ≠ 0) (he : twicePower l ν k ≤ 2*K) :
    ν ≠ 0 ∧ 4*ν^2 ≤ (B^(j+1))^2 ∧ 2*|ν| ≤ B^(j+1) ∧
    (B^j*(2*k+1))^2 ≤ (4*K)^2 ∧ B^j*|2*k+1| ≤ 4*K ∧
    2*B^j*|k| ≤ 4*K+B^j :=
  middle_bounds hK (pow_pos (show 0 < B by omega) j)
    (pow_le_pow_right₀ hB (Nat.le_succ j)) hd he

theorem geometric_last (hK : 0 < K) (hB : 1 ≤ B) {g : ℕ}
    (hd : back K (B^g) ν k ≠ 0) (he : twicePower l ν k ≤ 2*K) :
    ν ≠ 0 ∧ ν^2 ≤ 2*K ∧ (B^g*(2*k+1))^2 ≤ (4*K)^2 ∧
    B^g*|2*k+1| ≤ 4*K ∧ 2*B^g*|k| ≤ 4*K+B^g :=
  back_bounds hK (pow_pos (show 0 < B by omega) g) hd he

/-! ## Combining the sectors in the finite cone of Cone.lean -/

/-- The first sector is restricted to the geometric face before summation. -/
def compressed (K B : ℤ) (g : ℕ) (ν k : ℤ) : ℤ :=
  (if ν = 0 ∧ 0 ≤ k then 1 else 0) +
    (∑ j ∈ range g, between K (B^j) (B^(j+1)) ν k) + back K (B^g) ν k

theorem compressed_low (hK : 0 < K) (B : ℤ) (g : ℕ)
    (he : twicePower l ν k ≤ 2*K) : compressed K B g ν k = quadrant ν k := by
  rw [compressed, ← front_cutoff hK he, telescope]

lemma degree_majorizes (l ν k : ℤ) : twicePower l ν k ≤ 2*(coneDegree l ν k : ℤ) := by
  have hl := Duplication.twice_degree l
  have hv := Duplication.twice_degree (-ν)
  rw [show (-ν)*(-ν-1) = ν*(ν+1) by ring] at hv
  rw [coneDegree, Nat.cast_add, Nat.cast_add, twicePower, show 2*ν*k = 2*(ν*k) by ring]
  omega

open ECIdentity.Boxes (zp)

variable {R : Type*} [CommRing R]

/-- The discarded front terms vanish modulo t^(M+1), so the unrestricted
sector expansion reproduces the cone as a ring identity. -/
theorem sector_term {M : ℕ} {t : R} (hM : 0 < M) (ht : t^(M+1) = 0)
    (B : ℤ) (g : ℕ) (z : Rˣ) (b : ℕ) (l ν k : ℤ) :
    (compressed M B g ν k : R) * zp (-1:Rˣ) (l+ν) *
      t^coneDegree l ν k * zp z ((b:ℤ)*l+k) = term t z b l ν k := by
  rw [term_quadratic]
  by_cases he : twicePower l ν k ≤ 2*(M:ℤ)
  · rw [compressed_low (by omega : 0 < (M:ℤ)) B g he]
  · have h := degree_majorizes l ν k
    have hdeg : M+1 ≤ coneDegree l ν k := by omega
    rw [pow_eq_zero_of_le hdeg ht, mul_zero, zero_mul, mul_zero, zero_mul]

/-- Exact identification with the regularized Lambert quotient in the same
symmetric Laurent window as Cone.signedCone_eq. -/
theorem sector_cone {M U V b : ℕ} {t : R} (hM : 0 < M) (ht : t^(M+1) = 0)
    (hU : M < Boxes.tri (U+1)) (hb : 0 < b) (hV : b*(U+1)+M+1 ≤ V)
    (B : ℤ) (g : ℕ) (z : Rˣ) :
    (∑ l ∈ Boxes.spanIdx U, ∑ ν ∈ window U, ∑ w ∈ window V,
      (compressed M B g ν (w-b*l) : R) * Boxes.zp (-1:Rˣ) (l+ν) *
        t^coneDegree l ν (w-b*l) * Boxes.zp z w) =
    Boxes.normalized ht z b * ∏ n ∈ range M, (1-t^(n+1))^3 := by
  rw [← signedCone_eq ht hU hb hV z, signedCone]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro n _
  refine sum_congr rfl ?_
  intro w _
  simpa only [show (b:ℤ)*i+(w-b*i) = w by ring] using
    sector_term hM ht B g z b i n (w-b*i)

#print axioms endpoints
#print axioms telescope
#print axioms monotone_levels
#print axioms front_sign
#print axioms between_sign
#print axioms back_sign
#print axioms front_exact
#print axioms between_exact
#print axioms back_exact
#print axioms active_count
#print axioms energy
#print axioms nonnegative_energy
#print axioms energy_bounds
#print axioms common_cutoff
#print axioms theta_window
#print axioms front_necessary
#print axioms front_cutoff
#print axioms middle_range
#print axioms middle_bounds
#print axioms back_bounds
#print axioms geometric_face
#print axioms face_reflection
#print axioms unpaired_bounds
#print axioms geometric_middle
#print axioms geometric_last
#print axioms compressed_low
#print axioms degree_majorizes
#print axioms sector_term
#print axioms sector_cone

end ECIdentity.Sector
