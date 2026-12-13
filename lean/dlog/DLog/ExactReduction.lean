import DLog.KannanUnit

/-!
# Executable exact HKZ reduction after preliminary conditioning

Use a proposed unimodular basis first. Then find a shortest column in
every projected suffix, independently of the quality of the proposal.
This gives a constructive correctness proof for all valid rational Gram
matrices. KannanCost proves that the extra checked pass leaves the
prepared basis unchanged and bounds the enumeration charge.
-/

namespace DLog.ExactReduction

open Matrix DLog.Triangular DLog.Realization DLog.Segment
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (change Valid)
open DLog.GramLoop (Table store readTable)

variable {n : ℕ}

/-- Install an explicit shortest primitive column. -/
@[macro_inline] def firstMatrix (G : QMat (n+1)) : ZMat (n+1) :=
  PrimitiveColumn.extend (GramShortest.search G)

theorem first_unit (G : QMat (n+1)) : IsUnit (firstMatrix G) :=
  PrimitiveColumn.extend_unit _

theorem first_column {G : QMat (n+1)} (hg : Valid G) :
    (firstMatrix G).col 0 = GramShortest.search G :=
  PrimitiveColumn.extend_col_zero (GramShortest.search_primitive hg (Nat.succ_pos n))

theorem onTail_eq (M : ZMat n) : Kannan.onTail M = HKZ.extend M := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

/-- The rational computation is independent of any rotation used to
describe a real basis. -/
theorem project_gram {G : QMat (n+1)} {R : Mat (n+1)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) :
    castMatrix (Kannan.project G) = (HKZ.tailBlock R)ᵀ * HKZ.tailBlock R := by
  simpa only [Kannan.project, FastMatrix.tabulate_eq, HKZ.tailBlock] using
    RationalLLL.project_gram hr hg

theorem column_min {G : QMat (n+1)} {F : Mat (n+1)} (hf : F.det ≠ 0)
    (hg : castMatrix G = Fᵀ * F) (z : Z (n+1)) (hz : z ≠ 0) :
    (∑ i, ((F * castMat (firstMatrix G)) i 0) ^ 2) ≤ ∑ i, (point F z i) ^ 2 := by
  have hv : Valid G := ⟨F, hf, hg⟩
  have hc := first_column hv
  have hm : (F * castMat (firstMatrix G)).col 0 = point F (GramShortest.search G) := by
    rw [← hc]
    rfl
  have h := (GramShortest.search_spec hv (Nat.succ_pos n)).2 z hz
  have ht : (GramShortest.normSq G (GramShortest.search G) : ℝ) ≤
      (GramShortest.normSq G z : ℝ) := by exact_mod_cast h
  rw [GramShortest.normSq_cast hg, GramShortest.normSq_cast hg, ← hm] at ht
  simpa only [SplitGeometry.squared, dotProduct, Matrix.col_apply, sq] using ht

theorem start {G : QMat (n+1)} {F : Mat (n+1)} (hf : F.det ≠ 0)
    (hg : castMatrix G = Fᵀ * F) :
    ∃ U : Mat (n+1), Uᵀ * U = 1 ∧
      Positive (U * (F * castMat (firstMatrix G))) ∧
      MinLength (U * (F * castMat (firstMatrix G))) ((U * (F * castMat (firstMatrix G))) 0 0) := by
  obtain ⟨T, he, hp⟩ := GramMatrix.triangular_change hf (first_unit G)
  have hpos : Positive (T.U * (F * castMat (firstMatrix G))) := by rw [← he]; exact hp
  refine ⟨T.U, T.orth, hpos, HKZ.minLength_change T.orth (first_unit G) ?_⟩
  intro z hz
  refine le_trans ?_ (column_min hf hg z hz)
  let A := F * castMat (firstMatrix G)
  have hsum : (∑ i, ((T.U * A) i 0) ^ 2) = ∑ i, (A i 0) ^ 2 :=
    HKZ.rotate_sum T.orth (A.col 0)
  have hzero (i : Fin n) : (T.U * A) i.succ 0 = 0 := hpos.upper (Fin.succ_pos i)
  rw [Fin.sum_univ_succ] at hsum
  simp only [hzero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at hsum
  exact hsum.le

/-- Recursively install a shortest vector on each projected suffix.
Even the final size-reduction step is deferred until all columns are in
place. A matrix is stored explicitly before a recursive return. -/
def complete : {n : ℕ} → QMat n → Table n
  | 0, _ => store 1
  | _+1, G =>
    let M := FastMatrix.tabulate (firstMatrix G)
    let H := Kannan.project (change G M)
    let N := readTable (complete H)
    store (M * Kannan.onTail N)

theorem complete_spec {G : QMat n} {F : Mat n} (hf : F.det ≠ 0)
    (hg : castMatrix G = Fᵀ * F) :
    let M := readTable (complete G)
    IsUnit M ∧ ∃ U : Mat n, Uᵀ * U = 1 ∧ Positive (U * (F * castMat M)) ∧
      ProjectedShortest (U * (F * castMat M)) := by
  induction n with
  | zero =>
    simp only [complete, GramLoop.read_store]
    refine ⟨isUnit_one, 1, by simp, ?_, ?_⟩
    · exact ⟨fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro k d e i
      omega
  | succ n ih =>
    obtain ⟨U, hu, hp, hmin⟩ := start hf hg
    let M := firstMatrix G
    let R := U * (F * castMat M)
    let H := Kannan.project (change G M)
    have ht : castMatrix (change G M) = Rᵀ * R :=
      GramMatrix.gram_act hg (⟨M, U, first_unit G, hu⟩ : Canonical.Change _)
    have hq : castMatrix H = (HKZ.tailBlock R)ᵀ * HKZ.tailBlock R := project_gram hp ht
    obtain ⟨hn, W, hw, hr, hs⟩ := ih (HKZ.tailBlock_positive hp).det_pos.ne' hq
    let N := readTable (complete H)
    simp only [complete, FastMatrix.tabulate_eq, GramLoop.read_store, onTail_eq]
    refine ⟨(first_unit G).mul (HKZ.extend_isUnit hn), HKZ.extend W * U, ?_, ?_⟩
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (HKZ.extend W)ᵀ,
        HKZ.extend_orthogonal hw, Matrix.one_mul, hu]
    · rw [castMat_mul, ← Matrix.mul_assoc F, Matrix.mul_assoc (HKZ.extend W),
        ← Matrix.mul_assoc U]
      exact HKZ.combine hp hmin hn hw hr hs

/-- Precondition with the concrete Kannan routine, then confirm one
shortest projected vector at every position. -/
@[macro_inline] def unreduced (G : QMat n) : ZMat n :=
  let M := (Kannan.reduce n G).matrix
  FastMatrix.tabulate (M * readTable (complete (change G M)))

theorem unreduced_spec {G : QMat n} {F : Mat n} (hf : F.det ≠ 0)
    (hg : castMatrix G = Fᵀ * F) :
    ∃ T : Canonical.Change n, T.M = unreduced G ∧
      Positive (T.act F) ∧ ProjectedShortest (T.act F) := by
  let M := (Kannan.reduce n G).matrix
  have hm : IsUnit M := Kannan.reduce_unit n G
  have hc : IsUnit (castMat M) := hm.map (Int.castRingHom ℝ).mapMatrix
  have hn : (F * castMat M).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero hf ((isUnit_iff_isUnit_det _).mp hc).ne_zero
  have hB : castMatrix (change G M) = (F * castMat M)ᵀ * (F * castMat M) := by
    rw [GramMatrix.cast_change, hg, transpose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨ht, U, hu, hp, hs⟩ := complete_spec hn hB
  let N := readTable (complete (change G M))
  let T : Canonical.Change n := ⟨M*N, U, hm.mul ht, hu⟩
  have hT : T.act F = U * (F * castMat M * castMat N) := by
    simp only [T, Canonical.Change.act, castMat_mul, Matrix.mul_assoc]
  refine ⟨T, ?_, ?_⟩
  · exact (FastMatrix.tabulate_eq _).symm
  · rw [hT]
    exact ⟨hp, hs⟩

/-- An executable size-reduced exact HKZ proposal, including the
unconditional pass over projected shortest vectors. -/
def proposal : GramLoop.Proposal := fun _ G =>
  let M := unreduced G
  let L := RationalLLL.sizeReduce (change G M)
  store (M * L)

theorem reduced_spec {G : QMat n} {F : Mat n} (hf : F.det ≠ 0)
    (hg : castMatrix G = Fᵀ * F) :
    ∃ T : Canonical.Reduced F, T.change.M = readTable (proposal n G) := by
  obtain ⟨T, he, hp, hs⟩ := unreduced_spec hf hg
  have ht := T.normalize_spec F hp
  refine ⟨⟨T.normalize F hp, ht.1, ht.2.2.2 hs, ht.2.2.1⟩, ?_⟩
  simp only [proposal, GramLoop.read_store, ← he]
  rw [RationalLLL.sizeReduce_eq hp (GramMatrix.gram_act hg T)]
  rfl

theorem accepted {G : QMat n} (h : Valid G) :
    GramLoop.accepts G (readTable (proposal n G)) = true := by
  obtain ⟨F, hf, hg⟩ := h
  obtain ⟨T, ht⟩ := reduced_spec hf hg
  rw [← ht]
  exact GramLoop.accepts_reduced hg T

theorem no_fallback {G : QMat n} (h : Valid G) :
    GramLoop.choose proposal G h = readTable (proposal n G) :=
  GramLoop.no_fallback h (accepted h)

end DLog.ExactReduction
