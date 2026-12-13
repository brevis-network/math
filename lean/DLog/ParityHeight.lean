import DLog.ParityBasis
import DLog.ParityLevels
import DLog.PairInputBits

/-!
# Polynomial bit bounds for the orthogonally padded bases

A Gram–Schmidt column is the residual after projection onto the preceding
columns. This expresses each entry directly in terms of a single prefix
Gram inverse, avoiding a recursive growth estimate. The nested least
common multiples use at most the sum of the denominator bit bounds.
-/

namespace DLog.ParityHeight

open Matrix DLog.Triangular DLog.ParityBasis
open DLog.Realization (castMat)
open DLog.VoronoiDescent (Basis)
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec left project dualBasis)
open DLog.PairRows (Height Entries Coordinates detBits)

variable {n b k l : ℕ} {C : Basis n}

private def rational (C : Basis n) : QMat n := C.map (Int.castRingHom ℚ)

private theorem rational_cast (C : Basis n) : castMatrix (rational C) = castMat C := by
  ext i j
  simp [rational, castMatrix, castMat]

private theorem rotation (hc : C.det ≠ 0) :
    ∃ U : Mat n, Uᵀ * U = 1 ∧ Positive (U * castMat C) := by
  apply triangularize
  have he : (C.det : ℝ) = (castMat C).det := Int.cast_det C
  rw [← he]
  exact_mod_cast hc

private theorem castVec_inj : Function.Injective (castVec (d := n)) := by
  intro x y h
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun h i)

/-- Projecting out exactly the earlier columns isolates the given orthogonal
column. The rotation taking the basis to the QR frame is used only here. -/
private theorem column_eq {C : Basis (k + l)} (hc : C.det ≠ 0)
    (j : Fin (k + l)) (hj : j.val = k) :
    (orthogonalPart C).col j =
      (rational C).col j - project (left k l (rational C)) ((rational C).col j) := by
  obtain ⟨U, hu, hp⟩ := rotation hc
  have hh : Positive (U * castMatrix (rational C)) := by rw [rational_cast]; exact hp
  obtain ⟨hf, ht⟩ := RationalGeometry.rotate_project k l hu hh ((rational C).col j)
  apply castVec_inj
  apply mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det U).mpr (Matrix.isUnit_det_of_left_inverse hu))
  rw [RationalGeometry.cast_sub, mulVec_sub]
  let R := U * castMat C
  have hc₁ : U *ᵥ castVec ((orthogonalPart C).col j) =
      (diagonal fun i => R i i).col j :=
    congrArg (fun D : Mat (k + l) => D.col j) (orthogonalPart_rotate hu hp)
  have hc₂ : U *ᵥ castVec ((rational C).col j) = R.col j := by
    change (U * castMatrix (rational C)).col j = _
    rw [rational_cast]
  rw [hc₁, hc₂]
  rw [hc₂] at hf
  funext r
  rw [Pi.sub_apply, col_apply, diagonal_apply, col_apply]
  cases r using Fin.addCases with
  | left r =>
    have hne : Fin.castAdd l r ≠ j := by
      intro h
      have he : r.val = j.val := congrArg Fin.val h
      omega
    rw [if_neg hne]
    exact (sub_eq_zero.mpr (congrFun hf r).symm).symm
  | right r =>
    have hzero : (U *ᵥ castVec (project (left k l (rational C))
        ((rational C).col j))) (Fin.natAdd k r) = 0 := congrFun ht r
    rw [hzero, sub_zero]
    split
    · rename_i h
      rw [h]
    · rename_i h
      have hlt : j < Fin.natAdd k r := by
        have hle : j ≤ Fin.natAdd k r := by change j.val ≤ k + r.val; omega
        exact lt_of_le_of_ne hle (Ne.symm h)
      exact (hp.upper hlt).symm

def gramBits (n b : ℕ) : ℕ := n * (b + b + 1)

def dualBits (n b : ℕ) : ℕ := n * (b + 4 * detBits n (gramBits n b) + 1)

def columnBits (n b : ℕ) : ℕ := b + n * (dualBits n b + gramBits n b + 1) + 1

def commonBits (n b : ℕ) : ℕ := columnBits n b * n * n

/-- An explicit polynomial in the dimension and the input entry exponent. -/
def poly (n b : ℕ) : ℕ := commonBits n b + columnBits n b

private theorem project_height {F : QCols n k} (hk : k ≤ n)
    (hf : Entries F b) {x : QV n} (hx : Coordinates x b) :
    Coordinates (x - project F x) (columnBits n b) := by
  have hg : Entries (Fᵀ * F) (gramBits n b) := by
    simpa only [Fintype.card_fin, gramBits] using hf.transpose.mul hf
  have hi : Entries (Fᵀ * F)⁻¹ (4 * detBits n (gramBits n b)) :=
    (Entries.mono (H := 4 * detBits k (gramBits n b)) (PairRows.inverse hg)
      (Nat.mul_le_mul_left 4 (PairRows.detBits_mono hk)))
  have hD : Entries (dualBasis F) (dualBits n b) := by
    rw [dualBasis, RationalGeometry.inverse_eq]
    apply (hf.mul hi).mono
    rw [Fintype.card_fin, dualBits]
    exact Nat.mul_le_mul_right _ hk
  have hq : Coordinates (Fᵀ *ᵥ x) (gramBits n b) := by
    simpa only [Fintype.card_fin, gramBits] using hf.transpose.mulVec hx
  have hp := hD.mulVec hq
  rw [Fintype.card_fin] at hp
  intro r
  rw [Pi.sub_apply, sub_eq_add_neg]
  apply ((hx r).add (hp r).neg).mono
  unfold columnBits
  gcongr

/-- Every rational entry of the orthogonal list has numerator and
denominator bounded by the same power of two. -/
theorem orthogonal_entries (hc : C.det ≠ 0) (hh : ∀ i j, (C i j).natAbs ≤ 2 ^ b) :
    Entries (orthogonalPart C) (columnBits n b) := by
  intro r j
  generalize hj : j.val = k
  have hk : k ≤ n := by omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  subst n
  have hF : Entries (left k l (rational C)) b :=
    fun u v => Height.int (hh u (Fin.castAdd l v))
  have hx : Coordinates ((rational C).col j) b := fun u => Height.int (hh u j)
  change Height ((orthogonalPart C).col j r) _
  rw [column_eq hc j hj]
  exact project_height hk hF hx r

private theorem fold_bound {ι : Type} (f : ℕ → ι → ℕ) (H : ℕ)
    (hf : ∀ d i, f d i ≤ d * 2 ^ H) (s : List ι) (d : ℕ) :
    s.foldl f d ≤ d * 2 ^ (H * s.length) := by
  induction s generalizing d with
  | nil => simp
  | cons i s ih =>
    rw [List.foldl_cons, List.length_cons, Nat.mul_succ, Nat.add_comm, pow_add, ← Nat.mul_assoc]
    exact (ih (f d i)).trans (Nat.mul_le_mul_right _ (hf d i))

/-- Bound the nested LCM folds that the executable construction actually
uses. This bound does not require computing a second clearing factor. -/
theorem denominator_bound (hc : C.det ≠ 0) (hh : ∀ i j, (C i j).natAbs ≤ 2 ^ b) :
    den C ≤ 2 ^ (commonBits n b) := by
  have ht := orthogonal_entries hc hh
  let f := fun (i : Fin n) (e : ℕ) (j : Fin n) => Nat.lcm e (orthogonalPart C i j).den
  have hf (i : Fin n) (e : ℕ) (j : Fin n) : f i e j ≤ e * 2 ^ columnBits n b := by
    by_cases he : e = 0
    · simp [f, he]
    · exact (Nat.lcm_le_mul (Nat.pos_of_ne_zero he) (Rat.den_pos _)).trans
        (Nat.mul_le_mul_left _ (ht i j).2)
  let row := fun (d : ℕ) (i : Fin n) => (List.finRange n).foldl (f i) d
  have hrow (d : ℕ) (i : Fin n) : row d i ≤ d * 2 ^ (columnBits n b * n) := by
    simpa only [List.length_finRange] using
      fold_bound (f i) _ (hf i) (List.finRange n) d
  change (List.finRange n).foldl row 1 ≤ 2 ^ (columnBits n b * n * n)
  simpa only [List.length_finRange, one_mul] using
    fold_bound row _ hrow (List.finRange n) 1

private theorem suffix_column (hc : C.det ≠ 0) (i : ℕ) (j : Fin n) (hj : i ≤ j.val) :
    (rational (stage C i)).col j = (den C : ℚ) • (orthogonalPart C).col j := by
  obtain ⟨U, hu, hp⟩ := rotation hc
  have h : castVec ((den C : ℚ) • (orthogonalPart C).col j) =
      (den C : ℝ) • (castMatrix (orthogonalPart C)).col j := by
    funext r
    simp [castVec, castMatrix]
  apply castVec_inj
  apply mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det U).mpr (Matrix.isUnit_det_of_left_inverse hu))
  rw [h, mulVec_smul]
  change (U * castMatrix (rational (stage C i))).col j =
    ((den C : ℝ) • (U * castMatrix (orthogonalPart C))).col j
  rw [rational_cast, stage_rotate hu hp, orthogonalPart_rotate hu hp]
  funext r
  simp [padded, not_lt.mpr hj]

/-- Entrywise control also holds at the orthogonal initial basis and at
every stage past the last replacement. -/
theorem entry_bound (hc : C.det ≠ 0) (hh : ∀ i j, (C i j).natAbs ≤ 2 ^ b)
    (i : ℕ) (r j : Fin n) :
    (stage C i r j).natAbs ≤ 2 ^ poly n b := by
  have hd := denominator_bound hc hh
  by_cases hj : j.val < i
  · have he : stage C i r j = (den C : ℤ) * C r j :=
      congrFun (ParityBasis.prefix C hj) r
    rw [he, Int.natAbs_mul, Int.natAbs_natCast, poly, pow_add]
    exact Nat.mul_le_mul hd ((hh r j).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold columnBits; omega)))
  · have hd' : Height (den C : ℚ) (commonBits n b) := by
      simpa using Height.int (a := (den C : ℤ)) (by simpa using hd)
    have he : (↑(stage C i r j) : ℚ) = (den C : ℚ) * orthogonalPart C r j :=
      congrFun (suffix_column hc i j (le_of_not_gt hj)) r
    have hb : Height (↑(stage C i r j) : ℚ) (poly n b) := by
      rw [he]
      exact hd'.mul (orthogonal_entries hc hh r j)
    simpa using hb.1

theorem bound (hc : C.det ≠ 0) (hh : ∀ i j, (C i j).natAbs ≤ 2 ^ b) :
    ParityBuild.Height (stage C) (poly n b) :=
  fun i r j => entry_bound hc hh (i.val + 1) r j

end DLog.ParityHeight
