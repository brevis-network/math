import DLog.ExpansionPrecision
import DLog.WindowTheta

/-!
# Determinant and prefix covolume estimates

A positive integer Gram determinant gives a lower bound for the volume
of any independent set of integer columns. We transfer that estimate to
the triangularized prefix by an explicit inverse of the original block
basis and an entrywise determinant bound.
-/

namespace DLog.Precision

open Matrix Finset Triangular

noncomputable section

variable {k l D b J m n : ℕ}

/-- Integer matrices viewed over the reals. -/
def realMatrix {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℤ) : Matrix (Fin r) (Fin s) ℝ :=
  M.map (Int.castRingHom ℝ)

/-- The full-height first `k` columns of a matrix with `k + l` columns. -/
def prefixCols {α : Type*} (k l : ℕ) (M : Matrix (Fin D) (Fin (k + l)) α) :
    Matrix (Fin D) (Fin k) α := M.submatrix id (Fin.castAdd l)

theorem prefix_injective {M : Mat (k + l)} (hm : M.det ≠ 0) :
    Function.Injective (prefixCols k l M).mulVec := by
  have hi : Function.Injective M.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))
  exact mulVec_injective_iff.mpr
    ((mulVec_injective_iff.mp hi).comp (Fin.castAdd l) (Fin.castAdd_injective k l))

theorem integer_gram_ge_one (P : Matrix (Fin D) (Fin k) ℤ)
    (hp : Function.Injective (realMatrix P).mulVec) :
    1 ≤ ((realMatrix P)ᵀ * realMatrix P).det := by
  have hpos := (PosDef.conjTranspose_mul_self _ hp).det_pos
  rw [conjTranspose_eq_transpose_of_trivial] at hpos
  have he : (((Pᵀ * P).det : ℤ) : ℝ) = ((realMatrix P)ᵀ * realMatrix P).det := by
    rw [Int.cast_det]
    change (realMatrix (Pᵀ * P)).det = _
    rw [realMatrix, Matrix.map_mul, Matrix.transpose_map]
    rfl
  rw [← he] at hpos ⊢
  have hi : 0 < (Pᵀ * P).det := by exact_mod_cast hpos
  exact_mod_cast (show 1 ≤ (Pᵀ * P).det by omega)

/-- A Gram determinant upper bound from the entries of a rectangular matrix. -/
theorem gram_le (A : Matrix (Fin D) (Fin k) ℝ) {C : ℝ}
    (hk : k ≤ D) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    |(Aᵀ * A).det| ≤ (((D : ℝ) * C) ^ k) ^ 2 := by
  have hg (i j : Fin k) : |(Aᵀ * A) i j| ≤ (D : ℝ) * C ^ 2 := by
    rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t : Fin D, C ^ 2 := by
        refine sum_le_sum fun t _ => ?_
        rw [transpose_apply, abs_mul, sq]
        exact mul_le_mul (hA t i) (hA t j) (abs_nonneg _) hC
      _ = _ := by simp
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := Aᵀ * A) hg
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have hf : (k.factorial : ℝ) ≤ (D : ℝ) ^ k := by
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)
  refine h.trans ((mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_)
  rw [← mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
  ring

theorem orthogonal_entry_le {U : Mat D} (hu : Uᵀ * U = 1) (i j : Fin D) :
    |U i j| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have h := congrArg (fun M : Mat D => M j j) hu
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, ← sq] at h
  exact (single_le_sum (f := fun r => (U r j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq h

theorem inverse_entry_le {G U : Mat D} {C : ℝ} (hG : ∀ i j, |G i j| ≤ C)
    (hu : Uᵀ * U = 1) (i j : Fin D) :
    |(G * Uᵀ) i j| ≤ (D : ℝ) * C := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r : Fin D, C := by
      refine sum_le_sum fun r _ => ?_
      rw [abs_mul, transpose_apply]
      exact (mul_le_of_le_one_right (abs_nonneg _) (orthogonal_entry_le hu j r)).trans (hG i r)
    _ = _ := by simp

theorem prefix_product (H : Mat (k + l)) {R : Mat (k + l)} (hr : Positive R) :
    prefixCols k l (H * R) = prefixCols k l H * front k l R := by
  have hz (i : Fin l) (j : Fin k) : R (Fin.natAdd k i) (Fin.castAdd l j) = 0 := by
    apply hr.upper
    change j.val < k + i.val
    omega
  ext i j
  rw [prefixCols, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_add]
  simp only [hz, mul_zero, sum_const_zero, add_zero]
  rfl

theorem gram_product (H : Matrix (Fin D) (Fin k) ℝ) (T : Mat k) :
    ((H * T)ᵀ * (H * T)).det = (Hᵀ * H).det * T.det ^ 2 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ, det_mul, det_mul, det_transpose]
  ring

/-- Lower bound on the prefix volume after an arbitrary nonsingular integer
change of basis and an orthogonal triangularization. No inverse of the
integer change of basis is used in this estimate. -/
theorem inv_front_le {F G U : Mat (k + l)} {C : ℝ}
    (M : Matrix (Fin (k + l)) (Fin (k + l)) ℤ) (hm : (realMatrix M).det ≠ 0)
    (hG : G * F = 1) (hC : 0 ≤ C) (hg : ∀ i j, |G i j| ≤ C)
    (hu : Uᵀ * U = 1) (hr : Positive (U * (F * realMatrix M))) :
    (front k l (U * (F * realMatrix M))).det⁻¹ ≤
      (((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) * C)) ^ k := by
  let H := prefixCols k l (G * Uᵀ)
  let T := front k l (U * (F * realMatrix M))
  let P := prefixCols k l M
  have he : realMatrix P = H * T := by
    change prefixCols k l (realMatrix M) =
      prefixCols k l (G * Uᵀ) * front k l (U * (F * realMatrix M))
    rw [← prefix_product _ hr, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul,
      ← Matrix.mul_assoc, hG, Matrix.one_mul]
  have hpos : 1 ≤ ((realMatrix P)ᵀ * realMatrix P).det :=
    integer_gram_ge_one P (prefix_injective hm)
  rw [he, gram_product] at hpos
  have hH : ∀ i j, |H i j| ≤ ((k + l : ℕ) : ℝ) * C :=
    fun i j => inverse_entry_le hg hu i (Fin.castAdd l j)
  have hb := gram_le H (Nat.le_add_right _ _) (by positivity) hH
  have ht : 0 < T.det := hr.front_pos.det_pos
  rw [inv_le_iff_one_le_mul₀ ht]
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (by positivity) ht.le)).mp
  rw [one_pow, mul_pow]
  exact hpos.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (sq_nonneg _))

section Block

/-- The inverse in the original two blocks, before changing the integer basis. -/
def inverseBlock (S : Fin m → ℝ) (T : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks (diagonal S) 0 (Aᵀ * diagonal S) (diagonal T⁻¹)

theorem inverseBlock_mul {S : Fin m → ℝ} {T : Fin n → ℝ}
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (A : Matrix (Fin m) (Fin n) ℝ) :
    inverseBlock S T A * Poisson.blockBasis S T A = 1 := by
  have hs : diagonal S * diagonal S⁻¹ = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [Pi.inv_apply, mul_inv_cancel₀ (hS _).ne', diagonal_one]
  have ht : diagonal T⁻¹ * diagonal T = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [Pi.inv_apply, inv_mul_cancel₀ (hT _).ne', diagonal_one]
  rw [inverseBlock, Poisson.blockBasis, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hs, ht, Matrix.mul_neg,
    Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc (diagonal T⁻¹), Matrix.one_mul, Matrix.mul_one,
    neg_zero, add_neg_cancel, fromBlocks_one]

theorem inverseBlock_le {S : Fin m → ℝ} {T : Fin n → ℝ} {C : ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ 1) (hS : ∀ i, |S i| ≤ C) (hT : ∀ j, |(T j)⁻¹| ≤ C)
    (i j : Fin m ⊕ Fin n) : |inverseBlock S T A i j| ≤ C := by
  unfold inverseBlock
  cases i <;> cases j
  · rw [fromBlocks_apply₁₁, diagonal_apply]
    split
    · exact hS _
    · simpa only [abs_zero] using hC
  · simpa only [fromBlocks_apply₁₂, Matrix.zero_apply, abs_zero] using hC
  · rw [fromBlocks_apply₂₁, mul_diagonal, transpose_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans (hS _)
  · rw [fromBlocks_apply₂₂, diagonal_apply]
    split
    · exact hT _
    · simpa only [abs_zero] using hC

theorem det_width_le (hb : 4 ≤ b) {L : Fin (m + n) → ℕ} (hL : ∀ i, 0 < L i)
    (hvol : ∏ i, L i ≤ 2 ^ (2 * b)) {p : Box.ProductIndex (m + n) J}
    (hp : p ∈ Box.products b J L) :
    ‖(WindowTheta.det m n (Box.width L p) : ℂ)‖ ≤ 2 ^ (2 * bits b (m + n)) := by
  have hw := WindowTheta.det_pos (Box.width_pos L hL p)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, WindowTheta.det, det_diagonal]
  have hvol' : ∏ i, (L i : ℝ) ≤ 2 ^ (2 * b) := by exact_mod_cast hvol
  rw [Fin.prod_univ_add] at hvol'
  have hf : 1 ≤ ∏ i : Fin m, (L (Fin.castAdd n i) : ℝ) :=
    one_le_prod fun i _ => Nat.one_le_cast.mpr (hL _)
  have hs : 0 ≤ ∏ i : Fin n, (L (Fin.natAdd m i) : ℝ) := by positivity
  refine le_trans ?_ ((le_mul_of_one_le_left hs hf).trans (hvol'.trans ?_))
  · exact prod_le_prod (fun i _ => (Box.width_pos L hL p _).le)
      fun i _ => (Box.width_bounds hb hL hp (Fin.natAdd m i)).2
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (base_le_bits _ _))

theorem cost_of_prefix {B : ℕ} (hB : 1 ≤ B) (hDb : D ≤ 2 * b) (hk : k ≤ D)
    (hbudget : B ^ D ≤ 2 ^ (4 * b)) :
    (D * (D * (128 * (b + 1) * B))) ^ k ≤ 2 ^ (4 * bits b D) := by
  let q := 128 * (b + 1)
  let t := Nat.clog 2 q
  have hd : D ≤ q := by unfold q; omega
  have hq : 0 < q := by unfold q; omega
  have hm : q ≤ 2 ^ t := Nat.le_pow_clog (by decide) _
  have hc : D * (D * (q * B)) ≤ q ^ 3 * B := by
    refine (Nat.mul_le_mul hd (Nat.mul_le_mul_right (q * B) hd)).trans_eq ?_
    ring
  calc
    _ ≤ (q ^ 3 * B) ^ k := Nat.pow_le_pow_left hc _
    _ ≤ (q ^ 3 * B) ^ D := Nat.pow_le_pow_right (by positivity) hk
    _ = q ^ (3 * D) * B ^ D := by rw [mul_pow, pow_mul]
    _ ≤ (2 ^ t) ^ (3 * D) * 2 ^ (4 * b) := Nat.mul_le_mul (Nat.pow_le_pow_left hm _) hbudget
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change t * (3 * D) + 4 * b ≤ 4 * (b + D * t)
      nlinarith

/-- Uniform bound on the entries of the inverse, using the actual retained
widths and the reduced entries of the bilinear phase matrix. -/
theorem box_inverse_le {B : ℕ} (hb : 4 ≤ b) (hB : 1 ≤ B) {L : Fin (m + n) → ℕ}
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) {p : Box.ProductIndex (m + n) J}
    (hp : p ∈ Box.products b J L) {A : Matrix (Fin m) (Fin n) ℝ} (ha : ∀ i j, |A i j| ≤ 1)
    (i j : Fin m ⊕ Fin n) :
    |inverseBlock (Box.width L p ∘ Fin.castAdd n) (Box.width L p ∘ Fin.natAdd m) A i j| ≤
      ((128 * (b + 1) * B : ℕ) : ℝ) := by
  have hb' : B ≤ 128 * (b + 1) * B := Nat.le_mul_of_pos_left _ (by positivity)
  have hq : 128 * b ≤ 128 * (b + 1) * B :=
    le_trans (by omega : 128 * b ≤ 128 * (b + 1)) (Nat.le_mul_of_pos_right _ hB)
  refine inverseBlock_le (by positivity) ha ?_ ?_ i j
  · intro a
    rw [Function.comp_apply, abs_of_pos (Box.width_pos L hL p _)]
    exact (Box.width_bounds hb hL hp _).2.trans (by exact_mod_cast (hmax _).trans hb')
  · intro a
    rw [Function.comp_apply, abs_of_pos (inv_pos.mpr (Box.width_pos L hL p _))]
    refine le_trans ?_ (by exact_mod_cast hq :
      128 * (b : ℝ) ≤ ((128 * (b + 1) * B : ℕ) : ℝ))
    rw [inv_le_iff_one_le_mul₀' (Box.width_pos L hL p _)]
    exact (div_le_iff₀ (by positivity : 0 < 128 * (b : ℝ))).mp
      (Box.width_bounds hb hL hp _).1

/-- The transformed prefix has reciprocal covolume at most `2^(4λ)`.
Here `r` presents the original block coordinates in the chosen order. -/
theorem box_recip_le {B : ℕ} (hb : 4 ≤ b) (hD : m + n ≤ 2 * b) (hB : 1 ≤ B)
    (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b)) {L : Fin (m + n) → ℕ}
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B)
    {p : Box.ProductIndex (m + n) J} (hp : p ∈ Box.products b J L)
    {A : Matrix (Fin m) (Fin n) ℝ} (ha : ∀ i j, |A i j| ≤ 1)
    (r : Fin (k + l) ≃ Fin m ⊕ Fin n)
    (M : Matrix (Fin (k + l)) (Fin (k + l)) ℤ) (hm : (realMatrix M).det ≠ 0)
    {U : Mat (k + l)} (hu : Uᵀ * U = 1)
    (hr : Positive (U * ((WindowTheta.basis A (Box.width L p)).submatrix r r * realMatrix M))) :
    ‖((front k l (U *
      ((WindowTheta.basis A (Box.width L p)).submatrix r r * realMatrix M))).det : ℂ)⁻¹‖ ≤
      2 ^ (4 * bits b (m + n)) := by
  let S := Box.width L p ∘ Fin.castAdd n
  let T := Box.width L p ∘ Fin.natAdd m
  let G := (inverseBlock S T A).submatrix r r
  have hg : G * (WindowTheta.basis A (Box.width L p)).submatrix r r = 1 := by
    unfold G WindowTheta.basis
    rw [submatrix_mul_equiv]
    change (inverseBlock S T A * Poisson.blockBasis S T A).submatrix r r = 1
    rw [inverseBlock_mul (S := S) (T := T) (fun i => Box.width_pos L hL p _)
      (fun i => Box.width_pos L hL p _), submatrix_one_equiv]
  have hc : ∀ i j, |G i j| ≤ ((128 * (b + 1) * B : ℕ) : ℝ) :=
    fun i j => box_inverse_le hb hB hL hmax hp ha (r i) (r j)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.front_pos.det_pos]
  refine (inv_front_le M hm hg (by positivity) hc hu hr).trans ?_
  have hdim : k + l = m + n := by simpa using Fintype.card_congr r
  have hkl : k ≤ m + n := (Nat.le_add_right k l).trans_eq hdim
  rw [hdim]
  exact_mod_cast cost_of_prefix hB hD hkl hbudget

end Block

end
end DLog.Precision
