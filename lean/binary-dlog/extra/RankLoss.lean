import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Rank loss of a polynomial matrix over a field

We count the rank lost at any finite set of distinct trial points. Only
one nonvanishing polynomial minor is needed in the proof. Its rows and
columns do not have to be known by the algorithm.
-/

namespace Adaptive.RankLoss
open Matrix Polynomial Finset

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem column_factors {r k : ℕ}
    (B : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) F[X]) (a : F)
    (vanish : ∀ i j, eval a (B i (.inr j)) = 0) :
    (X-C a)^k ∣ B.det := by
  rw [det_apply']
  apply Finset.dvd_sum
  intro σ _
  refine dvd_mul_of_dvd_right ?_ _
  rw [Fintype.prod_sum_type]
  refine dvd_mul_of_dvd_right ?_ _
  have h : (∏ _ : Fin k, (X-C a)) ∣ ∏ j : Fin k, B (σ (.inr j)) (.inr j) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun j _ => dvd_iff_isRoot.mpr (vanish _ _)
  simpa using h

noncomputable def specialize (A : Matrix ι ι F[X]) (a : F) := A.map (evalRingHom a)

/-- Constant rank normal form at a point exposes divisible columns. -/
theorem multiplicity (A : Matrix ι ι F[X]) (a : F) :
    (X-C a)^(Fintype.card ι - (specialize A a).rank) ∣ A.det := by
  let M := specialize A a
  obtain ⟨V,U,e,hv,hu,h⟩ := M.exists_rank_normal_form
  let T := V.map C * A * U.map C
  let B := T.submatrix e.symm e.symm
  have hT : T.map (evalRingHom a) = V*M*U := by
    have hV (Z : Matrix ι ι F) : (Z.map C).map (evalRingHom a) = Z := by
      ext i j
      simp
    unfold T
    rw [Matrix.map_mul, Matrix.map_mul, hV, hV]
    rfl
  have hB (i j) : eval a (B i (.inr j)) = 0 := by
    change (T.map (evalRingHom a)) (e.symm i) (e.symm (.inr j)) = 0
    rw [hT, h]
    cases i <;> simp
  have factor := column_factors B a hB
  unfold B T at factor
  rw [det_submatrix_equiv_self, det_mul, det_mul] at factor
  have hV := (isUnit_iff_isUnit_det (V.map (C : F →+* F[X]))).mp
    (hv.map (C : F →+* F[X]).mapMatrix)
  have hU := (isUnit_iff_isUnit_det (U.map (C : F →+* F[X]))).mp
    (hu.map (C : F →+* F[X]).mapMatrix)
  exact hV.dvd_mul_left.mp (hU.dvd_mul_right.mp factor)

theorem degree (A : Matrix ι ι F[X]) (d : ℕ) (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ Fintype.card ι*d := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hd : (∏ i, A (σ i) i).natDegree ≤ Fintype.card ι*d := by
    refine (natDegree_prod_le univ (fun i => A (σ i) i)).trans ?_
    simpa using sum_le_card_nsmul univ (fun i => (A (σ i) i).natDegree) d
      (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rwa [hs, Units.neg_smul, one_smul, natDegree_neg]

theorem sum_roots (f : F[X]) (S : Finset F) :
    ∑ a ∈ S, rootMultiplicity a f ≤ f.natDegree := by
  classical
  calc
    _ = ∑ a ∈ S, f.roots.count a := by simp only [count_roots]
    _ ≤ ∑ a ∈ S ∪ f.roots.toFinset, f.roots.count a :=
      Finset.sum_le_sum_of_subset subset_union_left
    _ = ∑ a ∈ f.roots.toFinset, f.roots.count a := by
      symm
      apply sum_subset subset_union_right
      intro a _ ha
      exact Multiset.count_eq_zero_of_notMem fun h => ha (Multiset.mem_toFinset.mpr h)
    _ = f.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ _ := card_roots' _

omit [DecidableEq ι] in
theorem loss_sum (A : Matrix ι ι F[X]) (d : ℕ) (h : ∀ i j, (A i j).natDegree ≤ d)
    (S : Finset F) {r : ℕ} (rows cols : Fin r → ι)
    (minor : (A.submatrix rows cols).det ≠ 0) :
    ∑ a ∈ S, (r - (specialize A a).rank) ≤ r*d := by
  let B := A.submatrix rows cols
  have hB (i j) : (B i j).natDegree ≤ d := h _ _
  refine le_trans (b := ∑ a ∈ S, rootMultiplicity a B.det) (sum_le_sum ?_) ?_
  · intro a _
    have hr : (specialize B a).rank ≤ (specialize A a).rank :=
      (specialize A a).rank_submatrix_le rows cols
    refine (Nat.sub_le_sub_left hr r).trans ((le_rootMultiplicity_iff minor).mpr ?_)
    simpa using multiplicity B a
  · exact (sum_roots B.det S).trans (by simpa using degree B d hB)

omit [DecidableEq ι] in
theorem best_point (A : Matrix ι ι F[X]) (d : ℕ) (h : ∀ i j, (A i j).natDegree ≤ d)
    (S : Finset F) (pos : S.Nonempty) {r : ℕ} (rows cols : Fin r → ι)
    (minor : (A.submatrix rows cols).det ≠ 0) :
    ∃ a ∈ S, r - (specialize A a).rank ≤ r*d/S.card := by
  obtain ⟨a, ha, low⟩ := S.exists_min_image (fun x => r - (specialize A x).rank) pos
  refine ⟨a, ha, (Nat.le_div_iff_mul_le (card_pos.mpr pos)).mpr ?_⟩
  refine le_trans ?_ (loss_sum A d h S rows cols minor)
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum low

#print axioms multiplicity
#print axioms loss_sum
#print axioms best_point
end Adaptive.RankLoss
