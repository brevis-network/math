import DLog.ParityStep

/-!
# Projection of a closest vector from a padded basis

A closest-vector query on the old basis also minimizes the prefix component:
one can replace that prefix while keeping the old suffix fixed. After adding
one column, every later coefficient can be rounded independently to its parity
bit. Both comparisons are made in the original ambient dimension.
-/

namespace DLog.ParityBuild

open VoronoiDescent Matrix

variable {n : ℕ} {A : ℕ → Basis n}

/-- Columns from index `s` onward are orthogonal to all the others. -/
def OrthogonalTail (B : Basis n) (s : ℕ) : Prop :=
  ∀ j k : Fin n, s ≤ j.val → j ≠ k → B.col j ⬝ᵥ B.col k = 0

private theorem gram (B : Basis n) (x y : Coeff n) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ y) =
      ∑ j, ∑ k, x j * ((B.col j ⬝ᵥ B.col k) * y k) := by
  have eq : (B *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Bᵀ * B) *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec x Bᵀ, vecMul_transpose]
  rw [eq]
  simp only [dotProduct, mulVec, mul_apply, transpose_apply, col_apply, Finset.mul_sum]

private theorem tail_min {B : Basis n} {s : ℕ} (ho : OrthogonalTail B s)
    {x y : Coeff n} (hp : ∀ j : Fin n, j.val < s → x j = y j)
    (ht : ∀ j : Fin n, s ≤ j.val → |x j| ≤ |y j|) :
    lengthSq B x ≤ lengthSq B y := by
  rw [← Int.ofNat_le, lengthSq_int, lengthSq_int, gram, gram]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  by_cases hj : s ≤ j.val
  · by_cases he : j = k
    · subst k
      have hg : 0 ≤ B.col j ⬝ᵥ B.col j :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (ht j hj)) hg
      linarith only [h]
    · simp only [ho j k hj he, zero_mul, mul_zero, le_refl]
  · rw [hp j (lt_of_not_ge hj)]
    by_cases hk : s ≤ k.val
    · have he : k ≠ j := by intro e; subst k; contradiction
      rw [dotProduct_comm (B.col j), ho k j hk he, zero_mul, zero_mul]
    · rw [hp k (lt_of_not_ge hk)]

private theorem bit_le (z : Coeff n) (j : Fin n) :
    |bits (residue 2 z) j| ≤ |z j| := by
  by_cases h : z j = 0
  · simp [bits, residue, h]
  · refine le_trans ?_ (Int.one_le_abs h)
    have ht := ZMod.val_lt (residue 2 z j)
    simp only [bits, Int.abs_natCast]
    omega

theorem zero_of_orthogonal (ho : OrthogonalTail (A 0) 0) : Zero A := by
  intro z
  exact tail_min ho (fun _ hj => False.elim ((Nat.not_lt_zero _) hj)) (fun j _ => bit_le z j)

private theorem cross {B : Basis n} (i : Fin n) (ho : OrthogonalTail B i.val)
    (x y : Coeff n) :
    point ℚ B (front i x) ⬝ᵥ point ℚ B (y - front i y) = 0 := by
  have he : (B *ᵥ (y - front i y)) ⬝ᵥ (B *ᵥ front i x) = 0 := by
    rw [gram]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hj : j < i
    · simp [front, hj]
    by_cases hk : k < i
    · have hs : i.val ≤ j.val := le_of_not_gt hj
      have hne : j ≠ k := ne_of_gt (lt_of_lt_of_le hk (le_of_not_gt hj))
      simp [ho j k hs hne]
    · simp [front, hk]
  rw [dotProduct_comm]
  simpa only [point, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] using
    congrArg (Int.cast (R := ℚ)) he

private theorem project {B : Basis n} (i : Fin n) (ho : OrthogonalTail B i.val)
    (v : Vec ℚ n) (y : Coeff n)
    (hy : ∀ w, normSq (v - point ℚ B y) ≤ normSq (v - point ℚ B w))
    (w : Coeff n) :
    normSq (v - point ℚ B (front i y)) ≤ normSq (v - point ℚ B (front i w)) := by
  let u := y - front i y
  have eq (a : Coeff n) :
      normSq (v - point ℚ B (front i a + u)) =
        normSq (v - point ℚ B (front i a)) - 2 * (v ⬝ᵥ point ℚ B u) +
          normSq (point ℚ B u) := by
    rw [point_add, ← sub_sub, normSq_sub, sub_dotProduct,
      show point ℚ B (front i a) ⬝ᵥ point ℚ B u = 0 from cross i ho a y, sub_zero]
  have h := hy (front i w + u)
  have he := eq y
  rw [show front i y + u = y by unfold u; abel] at he
  rw [eq, he] at h
  linarith only [h]

private theorem share {B C : Basis n} (i : Fin n)
    (ha : ∀ j : Fin n, j < i → C.col j = B.col j) (x : Coeff n) :
    point ℚ C (front i x) = point ℚ B (front i x) := by
  funext r
  simp only [point, mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < i
  · have e : C r j = B r j := congrFun (ha j hj) r
    rw [e]
  · simp [front, hj]

private theorem rescale (C : Basis n) (i : Fin n) (r : Class n 2) (k : ℤ)
    (x : Coeff n) :
    (lengthSq C (answer i r k x) : ℚ) =
      4 * normSq (target C i r k - point ℚ C (front i x)) := by
  rw [lengthSq_cast, answer, point_add, two_smul, point_add]
  simp only [normSq, target, dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The projected query gives a minimizer for every fixed central coordinate.
The later columns are independent and retain the shortest parity bits. -/
theorem step_of_orthogonal
    (ho : ∀ s : ℕ, OrthogonalTail (A s) s)
    (ha : ∀ i j : Fin n, j < i → (A (i.val + 1)).col j = (A i.val).col j) :
    Step A := by
  intro i z y hy
  let r := residue 2 z
  have hr : residue 2 z = residue 2 (bits r) := by
    funext j
    change r j = ((bits r j : ℤ) : ZMod 2)
    simp [bits]
  obtain ⟨w, hw⟩ := residue_difference hr
  refine le_trans (b := lengthSq (A (i.val+1)) (answer i r (z i) w)) ?_ ?_
  · rw [← Nat.cast_le (α := ℚ), rescale, rescale, share i (ha i), share i (ha i)]
    exact mul_le_mul_of_nonneg_left (project i (ho _) _ y hy w) (by norm_num)
  · apply tail_min (ho _)
    · intro j hj
      by_cases hji : j = i
      · subst j
        simp [answer, seed, front]
      · have hlt : j < i := lt_of_le_of_ne (Nat.le_of_lt_succ hj : j ≤ i) hji
        simpa only [answer, Pi.add_apply, Pi.smul_apply, seed, if_neg hji, front,
          if_pos hlt] using (congrFun hw j).symm
    · intro j hj
      have hlt : i < j := hj
      simpa only [answer, Pi.add_apply, Pi.smul_apply, seed, if_neg (ne_of_gt hlt), front,
        if_neg (not_lt_of_ge hlt.le), smul_zero, add_zero] using bit_le z j

end DLog.ParityBuild
