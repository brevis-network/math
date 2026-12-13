import DLog.ReductionSpec
import DLog.HKZFirst

/-!
# Confirming an already reduced Gram matrix

For an HKZ basis every shortest-vector search keeps the leading column.
The confirmation pass therefore returns the identity. We count its search
nodes across the successive projected suffixes.
-/

namespace DLog.ReductionSpec

open Matrix DLog.Triangular DLog.Segment DLog.SizeReduction
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first search)

variable {n : ℕ}

private theorem fold_fixed {α β : Type*} (f : α → β → α) (xs : List β) (a : α)
    (h : ∀ x, f a x = a) : xs.foldl f a = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, h, ih]

/-- All nonpivot entries of the first unit vector vanish, so every
Bézout update is skipped and no final sign change is needed. -/
theorem extend_first (n : ℕ) : PrimitiveColumn.extend (GramShortest.first n) = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [PrimitiveColumn.extend, dif_pos (Nat.succ_pos _)]
    dsimp only
    rw [fold_fixed]
    · rfl
    · intro j
      have h : j = ⟨0, Nat.succ_pos n⟩ ∨ GramShortest.first (n + 1) j = 0 := by
        by_cases hj : j.val = 0
        · exact Or.inl (Fin.ext hj)
        · exact Or.inr (by simp [GramShortest.first, hj])
      exact if_pos h

private theorem back_entry {d k m : ℕ} (e : d = k + m) (R : Mat d) (i j : Fin m) :
    back k m (e ▸ R) i j = R ((Fin.natAdd k i).cast e.symm) ((Fin.natAdd k j).cast e.symm) := by
  subst d
  rfl

theorem projected_tail {R : Mat (n + 1)} (hk : ProjectedShortest R) :
    ProjectedShortest (HKZ.tailBlock R) := by
  intro k d e i hi
  subst n
  let h : k + d + 1 = k + 1 + d := by omega
  have he : back (k + 1) d (h ▸ R) = back k d (HKZ.tailBlock R) := by
    ext j l
    rw [back_entry, back, HKZ.tailBlock, submatrix_apply, submatrix_apply]
    congr 1 <;> apply Fin.ext <;> simp <;> omega
  have hh := hk (k + 1) d h i hi
  dsimp only at hh ⊢
  rwa [he] at hh

theorem Reduced.project {G : QMat (n + 1)} (h : Reduced G) : Reduced (Kannan.project G) := by
  obtain ⟨R, hp, hg, hk, hs⟩ := h
  exact ⟨_, HKZ.tailBlock_positive hp, ExactReduction.project_gram hp hg, projected_tail hk,
    fun {_ _} hij => hs (Fin.succ_lt_succ_iff.mpr hij)⟩

private theorem valid_triangular {G : QMat n} (h : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, hg⟩ := h
  obtain ⟨U, hu, hp⟩ := triangularize hf
  exact ⟨U * F, hp, by rw [hg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hu, Matrix.one_mul]⟩

theorem reduced_zero {G : QMat 0} (h : Valid G) : Reduced G := by
  obtain ⟨R, hp, hg⟩ := valid_triangular h
  refine ⟨R, hp, hg, ?_, fun {i} => Fin.elim0 i⟩
  intro k d e i
  omega

theorem reduced_one {G : QMat 1} (h : Valid G) : Reduced G := by
  obtain ⟨R, hp, hg⟩ := valid_triangular h
  refine ⟨R, hp, hg, ?_, fun {i j} hij => (not_lt_of_ge (Subsingleton.elim j i).le hij).elim⟩
  intro k d e i hi
  have hd : d = 1 := by omega
  subst d
  have hk : k = 0 := by omega
  subst k
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change MinLength R (R 0 0)
  intro z hz
  have hz0 : z 0 ≠ 0 := by
    intro he
    apply hz
    funext j
    rw [Subsingleton.elim j 0]
    exact he
  have hle : 1 ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have hsq := one_le_pow₀ (n := 2) hle
  rw [sq_abs] at hsq
  simp only [Fin.sum_univ_one, point, mulVec, dotProduct, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) hsq

/-- Confirming the first column of a reduced basis requires no change. -/
theorem Reduced.firstMatrix {G : QMat (n + 1)} (h : Reduced G) :
    ExactReduction.firstMatrix G = 1 := by
  rw [ExactReduction.firstMatrix, (GramShortest.search_eq_first_iff h.valid
    (Nat.succ_pos _)).mpr h.head, extend_first]

private theorem change_identity (G : QMat n) : change G 1 = G := by
  rw [change, Matrix.map_one _ (map_zero _) (map_one _)]
  simp [FastMatrix.tabulate_eq]

private theorem onTail_identity (n : ℕ) : Kannan.onTail (1 : ZMat n) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Kannan.onTail, Matrix.one_apply, eq_comm]

/-- The complete pass leaves every already reduced Gram basis unchanged. -/
theorem Reduced.complete {G : QMat n} (h : Reduced G) :
    GramLoop.readTable (ExactReduction.complete G) = 1 := by
  induction n with
  | zero => rw [ExactReduction.complete, GramLoop.read_store]
  | succ n ih =>
    simp only [ExactReduction.complete, GramLoop.read_store, FastMatrix.tabulate_eq,
      h.firstMatrix, change_identity, ih h.project, onTail_identity, Matrix.one_mul]

/-- Mirror the active matrices of `ExactReduction.complete`, counting every
node of the shortest-vector tree at each recursion depth. -/
def confirmationNodes : {n : ℕ} → QMat n → ℕ
  | 0, _ => 0
  | _ + 1, G =>
    let M := FastMatrix.tabulate (ExactReduction.firstMatrix G)
    let H := Kannan.project (change G M)
    QuasiNodes.nodes G + confirmationNodes H

theorem Reduced.confirmationNodes_step {G : QMat (n + 1)} (h : Reduced G) :
    confirmationNodes G = QuasiNodes.nodes G + confirmationNodes (Kannan.project G) := by
  simp only [confirmationNodes, FastMatrix.tabulate_eq, h.firstMatrix, change_identity]

private theorem cost_mono (n : ℕ) :
    (6 : ℝ) ^ n * Real.sqrt n ^ n ≤ 6 ^ (n + 1) * Real.sqrt (n + 1 : ℕ) ^ (n + 1) := by
  have h₁ : Real.sqrt n ≤ Real.sqrt (n + 1 : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have h₂ : 1 ≤ Real.sqrt (n + 1 : ℕ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos n)
  have h₃ := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ n).trans
    (pow_le_pow_right₀ h₂ (Nat.le_succ n))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) h₃
    (by positivity) (by positivity)

/-- A reduced rank `n` input incurs one tree in each rank from `n` to one.
The leading factor `n` also covers the rank-zero base case. -/
theorem Reduced.confirmationNodes_le {G : QMat n} (h : Reduced G) :
    (confirmationNodes G : ℝ) ≤ (n : ℝ) * 6 ^ n * Real.sqrt n ^ n := by
  induction n with
  | zero => simp [confirmationNodes]
  | succ n ih =>
    have hstep := h.confirmationNodes_step
    have hp := ih h.project
    rw [mul_assoc] at hp
    have hp' := hp.trans (mul_le_mul_of_nonneg_left (cost_mono n) (by positivity))
    obtain ⟨R, hr, hg, hk, _⟩ := h
    have htree := (QuasiNodes.nodes_le_of_hkz hr hg hk).trans (QuasiNodes.bound_le n)
    rw [hstep, Nat.cast_add]
    refine (add_le_add htree hp').trans_eq ?_
    push_cast
    ring

end DLog.ReductionSpec
