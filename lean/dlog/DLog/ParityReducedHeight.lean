import DLog.ParityBound

/-!
# Bit lengths of the integral LLL output

The last row of the inverse change of basis is nonzero. Consequently at
least one original generator projects onto the last Gram–Schmidt line
with a nonzero integer coefficient. Its length controls that last diagonal
entry. The prefix energy bound and size reduction then control every
column of the output. Cramer's rule gives a bound on the integer change
of basis as well.
-/

namespace DLog.ParityReducedHeight

open Matrix
open DLog.VoronoiDescent (Basis)
open DLog.ParityTransfer (gram reduce)
open DLog.Triangular (Mat Positive triangularize)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (castMat)
open DLog.RationalLLL (lll lll_terminal sizeReduce sizeReduce_spec)
open DLog.GramMatrix (Valid change)
open DLog.SizeReduction (SizeReduced)

variable {n b : ℕ} {B : Basis n}

/-- Exponent for entries of the reduced basis. -/
def bits (n b : ℕ) : ℕ := b + n

/-- Exponent for entries of the unimodular transformation. -/
def matrixBits (n b : ℕ) : ℕ := (n + bits n b) * n

/-- Every positive triangular factor of the final Gram matrix is size reduced. -/
theorem lll_size_reduced {G : QMat n} {R : Mat n} (hg : Valid G)
    (hr : Positive R) (hR : castMatrix (change G (lll G)) = Rᵀ * R) :
    SizeReduced R := by
  obtain ⟨N, hu, _, hout, _⟩ := lll_terminal hg
  obtain ⟨F, hf, hF⟩ := hg.change hu
  obtain ⟨U, hU, hp⟩ := triangularize hf
  have hG : castMatrix (change G N) = (U * F)ᵀ * (U * F) := by
    rw [hF, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  obtain ⟨hp', _, hs, _⟩ := sizeReduce_spec hp hG
  have hout' : lll G = N * sizeReduce (change G N) := by
    simpa only [sizeReduce, FastMatrix.tabulate_eq] using hout
  have he : Rᵀ * R = (U * F * castMat (sizeReduce (change G N)))ᵀ *
      (U * F * castMat (sizeReduce (change G N))) := by
    rw [← hR, hout', ReductionSpec.change_mul, GramMatrix.cast_change, hG]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [SplitGeometry.gram_unique hr hp' he]
  exact hs

private theorem column_sq {R : Mat n} (hR : castMatrix (gram B) = Rᵀ * R) (j : Fin n) :
    ∑ i, (B i j : ℝ) ^ 2 = ∑ i, (R i j) ^ 2 := by
  rw [ParityTransfer.gram_cast] at hR
  have h := congrArg (fun A : Mat n => A j j) hR
  simp only [Matrix.mul_apply, transpose_apply, castMat, Matrix.map_apply, ← sq] at h
  exact h

/-- The inverse transformation must use the last reduced basis vector
in at least one original generator. -/
private theorem last_diag_le {R : Mat n} (hr : Positive R)
    (hR : castMatrix (gram (B * reduce B)) = Rᵀ * R)
    (t : Fin n) (ht : ∀ i, i ≤ t) :
    ∃ k : Fin n, (R t t) ^ 2 ≤ ∑ i, (B i k : ℝ) ^ 2 := by
  obtain ⟨V, hv⟩ := (ParityTransfer.reduce_isUnit B).exists_right_inv
  have hv' : V * reduce B = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hv
  obtain ⟨k, hk⟩ : ∃ k, V t k ≠ 0 := by
    by_contra! h
    have he := congrArg (fun A : Basis n => A t t) hv'
    simp [Matrix.mul_apply, h] at he
  have hG : castMatrix (gram B) = (R * castMat V)ᵀ * (R * castMat V) := by
    calc
      _ = castMatrix (gram ((B * reduce B) * V)) := by rw [Matrix.mul_assoc, hv, Matrix.mul_one]
      _ = _ := by
        rw [ParityTransfer.gram_change, GramMatrix.cast_change, hR, transpose_mul]
        simp only [Matrix.mul_assoc]
  have he : (R * castMat V) t k = R t t * (V t k : ℝ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · rfl
    · intro j _ hj
      rw [hr.upper (lt_of_le_of_ne (ht j) hj), zero_mul]
  have hk' : (1 : ℝ) ≤ (V t k : ℝ) ^ 2 := by
    have hs : (1 : ℤ) ^ 2 ≤ (V t k) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_one]; exact Int.one_le_abs hk)
    rw [one_pow] at hs
    exact_mod_cast hs
  refine ⟨k, ?_⟩
  rw [column_sq hG]
  calc
    _ ≤ (R t t) ^ 2 * (V t k : ℝ) ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hk'
    _ = ((R * castMat V) t k) ^ 2 := by rw [he, mul_pow]
    _ ≤ _ := Finset.single_le_sum (f := fun i => ((R * castMat V) i k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t)

/-- A single input column controls all the reduced columns. -/
theorem column_sq_le (hn : 0 < n) (hb : B.det ≠ 0) :
    ∃ k : Fin n, ∀ j : Fin n,
      ∑ i, ((B * reduce B) i j : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ n - 1) * ∑ i, (B i k : ℝ) ^ 2 := by
  have hg := ParityTransfer.gram_valid hb
  obtain ⟨R, hr, hR, he⟩ := ParityBound.lll_energy hg
  have hs := lll_size_reduced hg hr hR
  have hC : castMatrix (gram (B * reduce B)) = Rᵀ * R := by
    rw [ParityTransfer.gram_change]
    exact hR
  let t : Fin n := ⟨n - 1, by omega⟩
  have ht (i : Fin n) : i ≤ t := by simp only [Fin.le_def, t]; omega
  have ht' : t.val + 1 = n := by simp only [t]; omega
  obtain ⟨k, hk⟩ := last_diag_le hr hC t ht
  have hsum := he t
  simp only [ParityBound.energy, ht, if_true, ht'] at hsum
  refine ⟨k, fun j => ?_⟩
  rw [column_sq hC]
  exact (hs.column_sq_le hr j).trans (hsum.trans (mul_le_mul_of_nonneg_left hk
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))))

private theorem input_column_sq_le (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b) (k : Fin n) :
    ∑ i, (B i k : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ b) ^ 2 := by
  have h (i : Fin n) : (B i k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ b) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^b), ← Int.cast_abs,
      ← Int.natCast_natAbs]
    exact_mod_cast hh i k
  have hu := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
    (fun i => (B i k : ℝ) ^ 2) (((2 : ℝ) ^ b) ^ 2) (fun i _ => h i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) (sq_nonneg _))

/-- Each entry of the LLL output is bounded by `2^(b+n)`. -/
theorem bound (hb : B.det ≠ 0) (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b) (i j : Fin n) :
    ((B * reduce B) i j).natAbs ≤ 2 ^ bits n b := by
  obtain ⟨k, hk⟩ := column_sq_le (Nat.zero_lt_of_lt i.isLt) hb
  have h : ((B * reduce B) i j : ℝ) ^ 2 ≤ ((2 : ℝ) ^ bits n b) ^ 2 := by
    calc
      _ ≤ ∑ r, ((B * reduce B) r j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun r => ((B * reduce B) r j : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ((2 : ℝ)^n - 1) * ∑ r, (B r k : ℝ) ^ 2 := hk j
      _ ≤ (2 : ℝ)^n * (2^n * ((2 : ℝ)^b)^2) := mul_le_mul (sub_le_self _ zero_le_one)
        (input_column_sq_le hh k) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by rw [bits, pow_add]; ring
  rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ bits n b), ← Int.cast_abs,
    ← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- An elementary determinant bound over the integers. -/
theorem determinant_bound (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b) :
    B.det.natAbs ≤ 2 ^ ((n + b) * n) := by
  have ha (i j : Fin n) : |B i j| ≤ (2 : ℤ)^b := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh i j
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := B) ha
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : B.det.natAbs ≤ n.factorial * (2 ^ b) ^ n := by exact_mod_cast h
  have hf := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  refine h'.trans ((Nat.mul_le_mul_right _ hf).trans_eq ?_)
  rw [← mul_pow, ← pow_add, pow_mul]

/-- Bound an integral change of basis using the two endpoint heights. -/
theorem change_bound {U : Basis n} (hb : B.det ≠ 0)
    (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b)
    (hc : ∀ i j, ((B * U) i j).natAbs ≤ 2 ^ b) (i j : Fin n) :
    (U i j).natAbs ≤ 2 ^ ((n + b) * n) := by
  have hd : (B.updateCol i ((B * U).col j)).det.natAbs ≤ 2 ^ ((n + b) * n) := by
    apply determinant_bound
    intro r k
    by_cases hk : k = i
    · rw [hk, Matrix.updateCol_self, Matrix.col_apply]
      exact hc r j
    · rw [Matrix.updateCol_ne hk]
      exact hh r k
  have he : (B.updateCol i ((B * U).col j)).det = B.det * U i j := by
    have hcol : (B * U).col j = B *ᵥ U.col j := rfl
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, hcol, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  rw [he, Int.natAbs_mul] at hd
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hb)).trans hd

private theorem input_bound (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b) (i j : Fin n) :
    (B i j).natAbs ≤ 2 ^ bits n b :=
  (hh i j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b n))

/-- The actual unimodular transformation has entries of polynomial bit length. -/
theorem matrix_bound (hb : B.det ≠ 0) (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b) (i j : Fin n) :
    (reduce B i j).natAbs ≤ 2 ^ matrixBits n b :=
  change_bound hb (input_bound hh) (bound hb hh) i j

/-- The same exponent works for the integer inverse transformation. -/
theorem inverse_bound {V : Basis n} (hb : B.det ≠ 0) (hh : ∀ i j, (B i j).natAbs ≤ 2 ^ b)
    (hv : reduce B * V = 1) (i j : Fin n) :
    (V i j).natAbs ≤ 2 ^ matrixBits n b := by
  apply change_bound (ParityTransfer.reduce_det_ne_zero hb) (bound hb hh) _ i j
  rw [Matrix.mul_assoc, hv, Matrix.mul_one]
  exact input_bound hh

end DLog.ParityReducedHeight
