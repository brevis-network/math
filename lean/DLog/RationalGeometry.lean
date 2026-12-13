import DLog.SplitGeometry
import DLog.FastInverse

/-!
# Exact rational parameters of partial Poisson summation

Compute the prefix Gram determinant, the Gaussian energy and the phase angle
using the original rational columns. The orthogonal frame occurs only in the
proof that these computations agree with the analytic split.
-/

namespace DLog.RationalGeometry

open Matrix Triangular

abbrev QCols (d n : ℕ) := Matrix (Fin d) (Fin n) ℚ
abbrev QMat (d : ℕ) := QCols d d
abbrev QV (d : ℕ) := Fin d → ℚ

variable {d n m : ℕ}

noncomputable def castMatrix (M : QCols d n) : SplitGeometry.Cols d n :=
  M.map (Rat.cast : ℚ → ℝ)

noncomputable def castVec (x : QV d) : V d := fun i => (x i : ℝ)

/-- A rational expression for the inverse, including the singular convention. -/
@[macro_inline] def inverse (A : QMat d) : QMat d := FastMatrix.inverse A

theorem inverse_eq (A : QMat d) : inverse A = A⁻¹ := by
  exact FastMatrix.inverse_eq A

theorem cast_mul (A : QCols d n) (B : QCols n m) :
    castMatrix (A * B) = castMatrix A * castMatrix B := by
  ext i j
  exact RingHom.map_matrix_mul A B i j (Rat.castHom ℝ)

theorem cast_transpose (A : QCols d n) : castMatrix Aᵀ = (castMatrix A)ᵀ := rfl

theorem cast_det (A : QMat d) : (A.det : ℝ) = (castMatrix A).det :=
  (Rat.castHom ℝ).map_det A

theorem cast_inv (A : QMat d) : castMatrix A⁻¹ = (castMatrix A)⁻¹ := by
  have ha : castMatrix A.adjugate = (castMatrix A).adjugate :=
    (Rat.castHom ℝ).map_adjugate A
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    ← cast_det, ← ha]
  ext i j
  simp [castMatrix]

theorem cast_inverse (A : QMat d) : castMatrix (inverse A) = (castMatrix A)⁻¹ := by
  rw [inverse_eq, cast_inv]

theorem cast_mulVec (A : QCols d n) (x : QV n) :
    castVec (A *ᵥ x) = castMatrix A *ᵥ castVec x :=
  funext ((Rat.castHom ℝ).map_mulVec A x)

theorem cast_dot (x y : QV d) :
    ((x ⬝ᵥ y : ℚ) : ℝ) = castVec x ⬝ᵥ castVec y :=
  (Rat.castHom ℝ).map_dotProduct x y

theorem cast_add (x y : QV d) : castVec (x + y) = castVec x + castVec y := by
  funext i
  simp [castVec]

theorem cast_sub (x y : QV d) : castVec (x - y) = castVec x - castVec y := by
  funext i
  simp [castVec]

theorem cast_neg (x : QV d) : castVec (-x) = -castVec x := by
  funext i
  simp [castVec]

theorem cast_mat_sub (A B : QCols d n) :
    castMatrix (A - B) = castMatrix A - castMatrix B := by
  ext i j
  simp [castMatrix]

theorem cast_int (z : Z d) : castVec (fun i => (z i : ℚ)) = (fun i => (z i : ℝ)) := by
  funext i
  simp [castVec]

/-- The first and last blocks consist of entire columns of the original basis. -/
def left (k l : ℕ) (F : QMat (k + l)) : QCols (k + l) k := F.submatrix id (Fin.castAdd l)

def right (k l : ℕ) (F : QMat (k + l)) : QCols (k + l) l := F.submatrix id (Fin.natAdd k)

@[macro_inline] def dualBasis (A : QCols d n) : QCols d n := A * inverse (Aᵀ * A)

theorem cast_left (k l : ℕ) (F : QMat (k + l)) :
    castMatrix (left k l F) = SplitGeometry.left k l (castMatrix F) := rfl

theorem cast_right (k l : ℕ) (F : QMat (k + l)) :
    castMatrix (right k l F) = SplitGeometry.right k l (castMatrix F) := rfl

theorem cast_dualBasis (A : QCols d n) :
    castMatrix (dualBasis A) = SplitGeometry.dualBasis (castMatrix A) := by
  rw [dualBasis, cast_mul, cast_inverse, cast_mul, cast_transpose, SplitGeometry.dualBasis]

/-- Squared covolume of the prefix. -/
def gram (k l : ℕ) (F : QMat (k + l)) : ℚ := FastMatrix.det ((left k l F)ᵀ * left k l F)

/-- Orthogonal projection onto the prefix. -/
def project (A : QCols d n) (x : QV d) : QV d := dualBasis A *ᵥ (Aᵀ *ᵥ x)

/-- Shift plus a suffix lattice vector, with prefix coefficients zero. -/
def representative (k l : ℕ) (F : QMat (k + l)) (c : QV (k + l)) (z : Z l) : QV (k + l) :=
  right k l F *ᵥ (fun i => (z i : ℚ)) + c

def dualPoint (A : QCols d n) (w : Z n) : QV d := dualBasis A *ᵥ (fun i => (w i : ℚ))

/-- The two orthogonal components have rational squared lengths. -/
def energy (k l : ℕ) (F : QMat (k + l)) (c ξ : QV (k + l)) (p : Z l × Z k) : ℚ :=
  let A := left k l F
  let t := representative k l F c p.1
  let q := t - project A t
  let u := dualPoint A p.2 - project A ξ
  q ⬝ᵥ q + u ⬝ᵥ u

/-- The exact angle before reduction modulo one. -/
def angle (k l : ℕ) (F : QMat (k + l)) (c ξ : QV (k + l)) (p : Z l × Z k) : ℚ :=
  let A := left k l F
  let t := representative k l F c p.1
  ξ ⬝ᵥ (t - project A t) + dualPoint A p.2 ⬝ᵥ t

theorem energy_nonneg (k l : ℕ) (F : QMat (k + l)) (c ξ : QV (k + l))
    (p : Z l × Z k) : 0 ≤ energy k l F c ξ p := by
  have h (x : QV (k + l)) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact add_nonneg (h _) (h _)


section Gram

theorem cast_gram (k l : ℕ) (F : QMat (k + l)) :
    (gram k l F : ℝ) = (prefixGram k l (castMatrix F)).det := by
  rw [gram, FastMatrix.det_eq, cast_det, cast_mul, cast_transpose, cast_left]
  rfl

theorem volume_eq (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) :
    (front k l (U * castMatrix F)).det = Real.sqrt (gram k l F : ℝ) := by
  rw [cast_gram]
  exact front_covolume hu hr

theorem gram_pos (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) : 0 < gram k l F := by
  have h : 0 < (gram k l F : ℝ) := Real.sqrt_pos.mp
    ((volume_eq k l hu hr) ▸ hr.front_pos.det_pos)
  exact_mod_cast h

end Gram

section Coordinates

/-- In the rotated frame the bottom left block vanishes. -/
private theorem lower_zero (k l : ℕ) {R : Mat (k + l)} (hr : Positive R)
    (i : Fin l) (j : Fin k) : R (Fin.natAdd k i) (Fin.castAdd l j) = 0 := by
  apply hr.upper
  change j.val < k + i.val
  omega

private theorem dot_split (k l : ℕ) {U : Mat (k + l)} (hu : Uᵀ * U = 1)
    (x y : V (k + l)) :
    x ⬝ᵥ y =
      first k l (U *ᵥ x) ⬝ᵥ first k l (U *ᵥ y) + last k l (U *ᵥ x) ⬝ᵥ last k l (U *ᵥ y) := by
  have he : (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]
  rw [← he, dotProduct, Fin.sum_univ_add]
  rfl

private theorem rotate_left (k l : ℕ) (U F : Mat (k + l)) :
    U * SplitGeometry.left k l F = SplitGeometry.left k l (U * F) := rfl

private theorem rotate_right (k l : ℕ) (U F : Mat (k + l)) :
    U * SplitGeometry.right k l F = SplitGeometry.right k l (U * F) := rfl

private theorem rotate_transpose (k l : ℕ) {U F : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (x : V (k + l)) :
    (SplitGeometry.left k l F)ᵀ *ᵥ x =
      (front k l (U * F))ᵀ *ᵥ first k l (U *ᵥ x) := by
  have he : (SplitGeometry.left k l (U * F))ᵀ *ᵥ (U *ᵥ x) =
      (SplitGeometry.left k l F)ᵀ *ᵥ x := by
    rw [← rotate_left, transpose_mul, mulVec_mulVec, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [← he]
  funext j
  change (∑ i, (U * F) i (Fin.castAdd l j) * (U *ᵥ x) i) = _
  rw [Fin.sum_univ_add]
  simp only [lower_zero k l hr, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- The full-space dual matrix becomes the inverse transpose of the triangular
prefix in its first coordinates, with zero in its remaining coordinates. -/
theorem rotate_dual (k l : ℕ) {U F : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (y : V k) :
    let w := U *ᵥ (SplitGeometry.dualBasis (SplitGeometry.left k l F) *ᵥ y)
    first k l w = ((front k l (U * F))ᵀ)⁻¹ *ᵥ y ∧ last k l w = 0 := by
  let B := front k l (U * F)
  have hg : (SplitGeometry.left k l F)ᵀ * SplitGeometry.left k l F = Bᵀ * B :=
    gram_front hu hr
  have hb : IsUnit B.det := isUnit_iff_ne_zero.mpr hr.front_pos.det_pos.ne'
  dsimp only
  rw [SplitGeometry.dualBasis, hg, ← mulVec_mulVec, mulVec_mulVec _ U, rotate_left]
  constructor
  · change B *ᵥ (Bᵀ * B)⁻¹ *ᵥ y = (Bᵀ)⁻¹ *ᵥ y
    rw [mulVec_mulVec, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv B hb,
      Matrix.one_mul]
  · funext i
    change (∑ j, (U * F) (Fin.natAdd k i) (Fin.castAdd l j) * ((Bᵀ * B)⁻¹ *ᵥ y) j) = 0
    simp only [lower_zero k l hr, zero_mul, Finset.sum_const_zero]

/-- Conjugating the rational projector by the orthogonal frame gives the
coordinate projection with identity and zero diagonal blocks. -/
theorem rotate_project (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (x : QV (k + l)) :
    let y := U *ᵥ castVec (project (left k l F) x)
    first k l y = first k l (U *ᵥ castVec x) ∧ last k l y = 0 := by
  dsimp only
  rw [project, cast_mulVec, cast_dualBasis, cast_mulVec, cast_transpose, cast_left]
  obtain ⟨h₁, h₂⟩ := rotate_dual k l hu hr
    ((SplitGeometry.left k l (castMatrix F))ᵀ *ᵥ castVec x)
  refine ⟨h₁.trans ?_, h₂⟩
  have hi : IsUnit (front k l (U * castMatrix F))ᵀ.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr hr.front_pos.det_pos.ne'
  rw [rotate_transpose k l hu hr, mulVec_mulVec, nonsing_inv_mul _ hi, one_mulVec]

theorem rotate_dualPoint (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (z : Z k) :
    let w := U *ᵥ castVec (dualPoint (left k l F) z)
    first k l w = dual (front k l (U * castMatrix F)) z ∧ last k l w = 0 := by
  dsimp only
  rw [dualPoint, cast_mulVec, cast_dualBasis, cast_left, cast_int]
  exact rotate_dual k l hu hr (fun i => (z i : ℝ))

/-- Both projected components of the actual suffix representative. -/
theorem rotate_representative (k l : ℕ) (F : QMat (k + l)) (U : Mat (k + l))
    (c : QV (k + l)) (z : Z l) :
    let y := U *ᵥ castVec (representative k l F c z)
    first k l y = projectedShift (cross k l (U * castMatrix F))
      (first k l (U *ᵥ castVec c)) z ∧
    last k l y = point (back k l (U * castMatrix F)) z + last k l (U *ᵥ castVec c) := by
  dsimp only
  rw [representative, cast_add, cast_mulVec, cast_right, cast_int, mulVec_add,
    mulVec_mulVec, rotate_right]
  exact ⟨rfl, rfl⟩

private theorem first_sub (k l : ℕ) (x y : V (k + l)) :
    first k l (x - y) = first k l x - first k l y := rfl

private theorem last_sub (k l : ℕ) (x y : V (k + l)) :
    last k l (x - y) = last k l x - last k l y := rfl

end Coordinates

section Parameters

/-- The analytic energy evaluated at each integral coordinate pair is the
cast of an exact rational number, with no square roots in its definition. -/
theorem splitSq_eq (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F))
    (c ξ : QV (k + l)) (p : Z l × Z k) :
    SplitGeometry.splitSq (front k l (U * castMatrix F)) (back k l (U * castMatrix F))
        (last k l (U *ᵥ castVec c)) (first k l (U *ᵥ castVec ξ)) p =
      (energy k l F c ξ p : ℝ) := by
  obtain ⟨ht₁, ht₂⟩ := rotate_representative k l F U c p.1
  obtain ⟨hw₁, hw₂⟩ := rotate_dualPoint k l hu hr p.2
  have hp := rotate_project k l hu hr
  simp only [energy, Rat.cast_add, cast_dot, dot_split k l hu, cast_sub, mulVec_sub,
    first_sub, last_sub, (hp _).1, (hp _).2, ht₁, ht₂, hw₁, hw₂,
    sub_self, sub_zero, zero_dotProduct, zero_add, add_zero]
  rfl

/-- The rational phase includes the coupling of the dual point with the
full suffix representative. Only its prefix component survives in that dot product. -/
theorem splitPhase_eq (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F))
    (c ξ : QV (k + l)) (p : Z l × Z k) :
    SplitGeometry.splitPhase k l (U * castMatrix F) (U *ᵥ castVec c) (U *ᵥ castVec ξ) p =
      Complex.exp (2 * Real.pi * Complex.I * (angle k l F c ξ p : ℂ)) := by
  obtain ⟨ht₁, ht₂⟩ := rotate_representative k l F U c p.1
  obtain ⟨hw₁, hw₂⟩ := rotate_dualPoint k l hu hr p.2
  have hp := rotate_project k l hu hr
  rw [← Complex.ofReal_ratCast]
  simp only [angle, Rat.cast_add, cast_dot, dot_split k l hu, cast_sub, mulVec_sub,
    first_sub, last_sub, (hp _).1, (hp _).2, ht₁, ht₂, hw₁, hw₂,
    sub_self, sub_zero, zero_dotProduct, dotProduct_zero, zero_add, add_zero]
  rfl

/-- The rational determinant is the square of the positive prefix volume. -/
theorem gram_eq (k l : ℕ) {F : QMat (k + l)} {U : Mat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) :
    (gram k l F : ℝ) = (front k l (U * castMatrix F)).det ^ 2 := by
  rw [volume_eq k l hu hr, Real.sq_sqrt (by exact_mod_cast (gram_pos k l hu hr).le)]

/-! The following versions accept an existing real frame with rational
representatives for the basis, translation and modulation. -/

theorem gram_pos_of_cast (k l : ℕ) {F U : Mat (k + l)} {B : QMat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (hF : F = castMatrix B) : 0 < gram k l B := by
  subst F
  exact gram_pos k l hu hr

theorem volume_eq_of_cast (k l : ℕ) {F U : Mat (k + l)} {B : QMat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (hF : F = castMatrix B) :
    (front k l (U * F)).det = Real.sqrt (gram k l B : ℝ) := by
  subst F
  exact volume_eq k l hu hr

theorem splitSq_eq_of_cast (k l : ℕ) {F U : Mat (k + l)} {B : QMat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (hF : F = castMatrix B)
    {c ξ : V (k + l)} {a ν : QV (k + l)} (hc : c = castVec a) (hξ : ξ = castVec ν)
    (p : Z l × Z k) :
    SplitGeometry.splitSq (front k l (U * F)) (back k l (U * F))
        (last k l (U *ᵥ c)) (first k l (U *ᵥ ξ)) p =
      (energy k l B a ν p : ℝ) := by
  subst F c ξ
  exact splitSq_eq k l hu hr a ν p

theorem splitPhase_eq_of_cast (k l : ℕ) {F U : Mat (k + l)} {B : QMat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (hF : F = castMatrix B)
    {c ξ : V (k + l)} {a ν : QV (k + l)} (hc : c = castVec a) (hξ : ξ = castVec ν)
    (p : Z l × Z k) :
    SplitGeometry.splitPhase k l (U * F) (U *ᵥ c) (U *ᵥ ξ) p =
      Complex.exp (2 * Real.pi * Complex.I * (angle k l B a ν p : ℂ)) := by
  subst F c ξ
  exact splitPhase_eq k l hu hr a ν p

end Parameters

end DLog.RationalGeometry
