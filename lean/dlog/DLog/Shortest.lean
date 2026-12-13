import DLog.Segment

/-!
# Shortest vectors of real column lattices

The inverse basis matrix bounds the integer coefficients in every Euclidean
ball. Smith normal form for the cyclic module of a minimizer gives a basis
column dividing it, which must itself attain the same minimum.
-/

noncomputable section

namespace DLog.Shortest

open DLog.Triangular Matrix Module Metric

variable {n : ℕ}

/-- Every bounded Euclidean ball contains only finitely many coefficient
vectors of a nonsingular real basis. -/
theorem northcott {A : Mat n} (ha : A.det ≠ 0) :
    Northcott (fun z : Z n => ∑ i, (point A z i) ^ 2) where
  finite_le r := by
    let B : V n →L[ℝ] V n := A⁻¹.mulVecLin.toContinuousLinearMap
    refine (isCompact_closedBall (0 : Z n) (‖B‖ * Real.sqrt r)).finite_of_discrete.subset ?_
    intro z hz
    have hx : ‖point A z‖ ≤ Real.sqrt r := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (Finset.single_le_sum (f := fun j => (point A z j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
    have he : B (point A z) = fun i => (z i : ℝ) := by
      change A⁻¹ *ᵥ A *ᵥ _ = _
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), one_mulVec]
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [← Int.norm_cast_real, ← congrFun he i]
    exact (norm_le_pi_norm _ _).trans ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))

/-- A nonempty lattice basis admits a shortest nonzero coefficient vector. -/
theorem exists_shortest {A : Mat (n+1)} (ha : A.det ≠ 0) :
    ∃ x : Z (n+1), x ≠ 0 ∧ ∀ z : Z (n+1), z ≠ 0 →
      (∑ i, (point A x i) ^ 2) ≤ ∑ i, (point A z i) ^ 2 := by
  let := northcott ha
  exact Northcott.exists_min_image (fun z : Z (n+1) => ∑ i, (point A z i) ^ 2)
    {z | z ≠ 0} ⟨1, one_ne_zero⟩

/-- Every nonzero integer vector is an integer multiple of the first column
of a unimodular matrix. -/
theorem exists_smul_column {x : Z (n+1)} (hx : x ≠ 0) :
    ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, IsUnit M.det ∧
      ∃ a : ℤ, a ≠ 0 ∧ a • M.col 0 = x := by
  let b := Pi.basisFun ℤ (Fin (n+1))
  obtain ⟨d, s⟩ := (ℤ ∙ x).smithNormalForm b
  have hd : d = 1 := by
    have h := (LinearEquiv.toSpanNonzeroSingleton ℤ _ x hx).finrank_eq
    rw [finrank_self, finrank_eq_card_basis s.bN, Fintype.card_fin] at h
    exact h.symm
  subst d
  let c := s.bM.reindex (Equiv.swap 0 (s.f 0))
  let y : ℤ ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
  have he : (b.toMatrix c).col 0 = s.bM (s.f 0) := by
    funext i
    simp only [b, c, col_apply, Basis.toMatrix_apply, Pi.basisFun_repr,
      Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have hm : (s.bN.repr y 0 * s.a 0) • (b.toMatrix c).col 0 = x := by
    have h := s.bN.sum_repr y
    rw [Fin.sum_univ_one] at h
    rw [he, mul_smul, ← s.snf]
    exact congrArg Subtype.val h
  refine ⟨b.toMatrix c, isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip c),
    _, ?_, hm⟩
  intro h
  exact hx (by rw [← hm, h, zero_smul])

private theorem sq_le_smul (A : Mat n) (x : Z n) {a : ℤ} (ha : a ≠ 0) :
    (∑ i, (point A x i) ^ 2) ≤ ∑ i, (point A (a • x) i) ^ 2 := by
  have hc : (fun i => ((a • x) i : ℝ)) = (a : ℝ) • (fun i => (x i : ℝ)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  have h : 1 ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hs : 1 ≤ (a : ℝ) ^ 2 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one h 2
  simp only [point, hc, mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) hs

/-- A shortest nonzero lattice vector can be chosen as the first column
after an integral unimodular basis change. -/
theorem exists_unimodular {A : Mat (n+1)} (ha : A.det ≠ 0) :
    ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, IsUnit M.det ∧
      ∀ z : Z (n+1), z ≠ 0 →
        (∑ i, ((A * M.map (Int.cast : ℤ → ℝ)) i 0) ^ 2) ≤ ∑ i, (point A z i) ^ 2 := by
  obtain ⟨x, hx, hmin⟩ := exists_shortest ha
  obtain ⟨M, hM, a, hne, he⟩ := exists_smul_column hx
  refine ⟨M, hM, fun z hz => ?_⟩
  have h := sq_le_smul A (M.col 0) hne
  rw [he] at h
  exact h.trans (hmin z hz)

end DLog.Shortest
