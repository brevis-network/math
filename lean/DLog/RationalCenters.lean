import DLog.RationalGeometry
import DLog.SplitGeometry
import DLog.ExactBall

/-!
# Exact rational centers and squared lengths after partial Poisson summation

At each node the Gram matrix and the inner products with the shift suffice
to compute both the center and the remaining squared length. The rational
inputs do not contain the orthonormal frame.
-/

namespace DLog.RationalCenters

open Matrix Triangular SplitGeometry

variable {d n m : ℕ}

section Gram

private theorem last_zero {R : Mat (n + 1)} (hr : Positive R) (j : Fin n) :
    R (Fin.last n) j.castSucc = 0 := hr.upper (Fin.castSucc_lt_last j)

private theorem last_inv_zero {R : Mat (n + 1)} (hr : Positive R) (j : Fin n) :
    R⁻¹ (Fin.last n) j.castSucc = 0 := inv_upper hr (Fin.castSucc_lt_last j)

/-- In the last coordinate the solution of the normal equations is just
the last shift divided by the last diagonal. -/
theorem gram_last_center {R : Mat (n + 1)} (hr : Positive R) (c : V (n + 1)) :
    -((Rᵀ * R)⁻¹ *ᵥ (Rᵀ *ᵥ c)) (Fin.last n) =
      -c (Fin.last n) / R (Fin.last n) (Fin.last n) := by
  have ht : IsUnit Rᵀ.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr hr.det_pos.ne'
  rw [mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ ht, Matrix.mul_one]
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, last_inv_zero hr,
    inv_diag hr, div_eq_inv_mul]

/-- The last diagonal of the inverse Gram matrix is the reciprocal
of the squared Gram–Schmidt length. -/
theorem gram_last_sq {R : Mat (n + 1)} (hr : Positive R) :
    (((Rᵀ * R)⁻¹) (Fin.last n) (Fin.last n))⁻¹ = R (Fin.last n) (Fin.last n) ^ 2 := by
  rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, mul_apply, Fin.sum_univ_castSucc]
  simp [last_inv_zero hr, inv_diag hr, sq]

theorem gram_cut {R : Mat (n + 1)} (hr : Positive R) :
    cut (Rᵀ * R) = (cut R)ᵀ * cut R := by
  ext i j
  change (Rᵀ * R) i.castSucc j.castSucc = _
  rw [mul_apply, Fin.sum_univ_castSucc]
  simp only [transpose_apply, last_zero hr, zero_mul, add_zero]
  rfl

theorem gram_shift {R : Mat (n + 1)} (hr : Positive R) (c : V (n + 1)) (i : ℤ) :
    shifted (Rᵀ * R) (Rᵀ *ᵥ c) i = (cut R)ᵀ *ᵥ shifted R c i := by
  funext j
  simp only [shifted, mul_apply, mulVec, dotProduct, transpose_apply, cut, submatrix_apply,
    Fin.sum_univ_castSucc, last_zero hr, zero_mul, add_zero, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

/-- A thin QR factorization transports the Gram matrix and the
right-hand side of the normal equations. -/
private theorem gram_qr {X A : Cols d n} {R : Mat n} (hx : Xᵀ * X = 1)
    (he : A = X * R) (c : V d) :
    Aᵀ * A = Rᵀ * R ∧ Aᵀ *ᵥ c = Rᵀ *ᵥ (Xᵀ *ᵥ c) := by
  subst A
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, hx, Matrix.one_mul,
    mulVec_mulVec]
  trivial

private theorem qr_frame {U F : Mat n} (hu : Uᵀ * U = 1) : F = Uᵀ * (U * F) := by
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- The projected suffix uses the original shift `c`: projection is
automatic when paired against projected columns. -/
theorem suffix_gram {U F : Mat (n + m)} (hu : Uᵀ * U = 1) (hr : Positive (U * F))
    (c : V (n + m)) :
    let Y := projectOff (left n m F) (right n m F)
    let B := back n m (U * F)
    Yᵀ * Y = Bᵀ * B ∧ Yᵀ *ᵥ c = Bᵀ *ᵥ last n m (U *ᵥ c) := by
  have hx : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hu
  have h := project_suffix hx hr
  rw [← qr_frame hu] at h
  have he : (right n m Uᵀ)ᵀ *ᵥ c = last n m (U *ᵥ c) := by
    rw [right, transpose_submatrix, transpose_transpose]
    rfl
  have hg := gram_qr (orthogonal_blocks hx).2.1 h c
  rw [he] at hg
  exact hg

/-- The reversed dual uses the negative frequency as its shift. -/
theorem prefix_gram {U F : Mat (n + m)} (hu : Uᵀ * U = 1) (hr : Positive (U * F))
    (ξ : V (n + m)) :
    let D := revDual (left n m F)
    let R := dualR (front n m (U * F))
    Dᵀ * D = Rᵀ * R ∧ Dᵀ *ᵥ (-ξ) = Rᵀ *ᵥ ((-first n m (U *ᵥ ξ)) ∘ Fin.rev) := by
  have hx : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hu
  obtain ⟨_, _, _, h, horth, _⟩ := split_qr hx hr
  rw [← qr_frame hu] at h
  have he : (flipCols (left n m Uᵀ))ᵀ *ᵥ (-ξ) = (-first n m (U *ᵥ ξ)) ∘ Fin.rev := by
    rw [Matrix.mulVec_neg, flipCols, left, transpose_submatrix, transpose_submatrix,
      transpose_transpose]
    rfl
  have hg := gram_qr horth h (-ξ)
  rw [he] at hg
  exact hg

end Gram

open RationalGeometry (QMat QCols QV castVec castMatrix cast_inverse cast_mulVec cast_mul
  cast_mat_sub cast_neg cast_transpose cast_left cast_right)

section Rational

/-- Delete the final row and column of the current Gram matrix. -/
def minor (G : QMat (n + 1)) : QMat n := G.submatrix Fin.castSucc Fin.castSucc

/-- Once the final coefficient is fixed, update the inner products of
the remaining columns with the shift. -/
def update (G : QMat (n + 1)) (v : QV (n + 1)) (i : ℤ) : QV n :=
  fun j => G j.castSucc (Fin.last n) * i + v j.castSucc

/-- Rational back substitution. At a node with no assigned coefficient
in this block, solve the normal equations and read the last coordinate.
The assignment list is stored newest first. -/
def blockCenter : {n : ℕ} → QMat n → QV n → (List ℤ → ℚ) → List ℤ → ℚ
  | 0, _, _, tail, z => tail z
  | n + 1, G, v, tail, z =>
    match z.reverse with
    | [] => -((RationalGeometry.inverse G) *ᵥ v) (Fin.last n)
    | i :: t => blockCenter (minor G) (update G v i) tail t.reverse

/-- Squared lengths, from the last column to the first. -/
def blockSq : {n : ℕ} → QMat n → List ℚ
  | 0, _ => []
  | n + 1, G => ((RationalGeometry.inverse G) (Fin.last n) (Fin.last n))⁻¹ ::
      blockSq (minor G)

private theorem cast_minor (G : QMat (n + 1)) :
    castMatrix (minor G) = cut (castMatrix G) := rfl

private theorem cast_update (G : QMat (n + 1)) (v : QV (n + 1)) (i : ℤ) :
    castVec (update G v i) = shifted (castMatrix G) (castVec v) i := by
  funext j
  simp [update, shifted, castVec, castMatrix]

/-- Equality at all partial assignments, including ones outside the
enumerated ball. -/
theorem blockCenter_eq {G : QMat n} {v : QV n} {R : Mat n} {c : V n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (hv : castVec v = Rᵀ *ᵥ c)
    (tail : List ℤ → ℚ) :
    (fun z => (blockCenter G v tail z : ℝ)) = triangularCenter R c (fun z => (tail z : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [blockCenter, triangularCenter, branch]
    cases z.reverse with
    | nil =>
      change ((-(((RationalGeometry.inverse G) *ᵥ v) (Fin.last n)) : ℚ) : ℝ) = _
      rw [Rat.cast_neg]
      change -(castVec (RationalGeometry.inverse G *ᵥ v)) (Fin.last n) = _
      rw [cast_mulVec, cast_inverse, hg, hv, gram_last_center hr]
    | cons i t =>
      have hg' : castMatrix (minor G) = (cut R)ᵀ * cut R := by
        rw [cast_minor, hg, gram_cut hr]
      have hv' : castVec (update G v i) = (cut R)ᵀ *ᵥ shifted R c i := by
        rw [cast_update, hg, hv, gram_shift hr]
      exact congrFun (ih (cut_positive hr) hg' hv') t.reverse

theorem blockSq_spec {G : QMat n} {R : Mat n} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) :
    (∀ q ∈ blockSq G, 0 < q) ∧ ExactBall.lengths (blockSq G) = (lengths R).reverse := by
  induction n with
  | zero => simp [blockSq, ExactBall.lengths, lengths]
  | succ n ih =>
    let q := ((RationalGeometry.inverse G) (Fin.last n) (Fin.last n))⁻¹
    let h := R (Fin.last n) (Fin.last n)
    have hh : 0 < h := hr.diag _
    have he : (q : ℝ) = h ^ 2 := by
      unfold q
      rw [Rat.cast_inv]
      change ((castMatrix (RationalGeometry.inverse G)) (Fin.last n) (Fin.last n))⁻¹ = _
      rw [cast_inverse, hg, gram_last_sq hr]
    have hq : 0 < q := by
      have : 0 < (q : ℝ) := he.symm ▸ pow_pos hh 2
      exact_mod_cast this
    have hg' : castMatrix (minor G) = (cut R)ᵀ * cut R := by rw [cast_minor, hg, gram_cut hr]
    obtain ⟨hp, hl⟩ := ih (cut_positive hr) hg'
    rw [blockSq]
    refine ⟨?_, ?_⟩
    · exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hq) (hp x)
    · change Real.sqrt (q : ℝ) :: ExactBall.lengths (blockSq (minor G)) = _
      rw [he, Real.sqrt_sq hh.le, hl, lengths, lengths, List.ofFn_succ', List.concat_eq_append,
        List.reverse_concat]
      rfl

end Rational

section Split

/-- The projected suffix in the original rational coordinates. -/
@[macro_inline] def suffixBasis (n m : ℕ) (F : QMat (n + m)) : QCols (n + m) m :=
  let A := RationalGeometry.left n m F
  let W := RationalGeometry.right n m F
  W - A * (RationalGeometry.inverse (Aᵀ * A) * (Aᵀ * W))

/-- The reversed dual of the prefix, still in the original coordinates. -/
@[macro_inline] def prefixBasis (n m : ℕ) (F : QMat (n + m)) : QCols (n + m) n :=
  (RationalGeometry.dualBasis (RationalGeometry.left n m F)).submatrix id Fin.rev

theorem cast_suffixBasis (n m : ℕ) (F : QMat (n + m)) :
    castMatrix (suffixBasis n m F) =
      projectOff (left n m (castMatrix F)) (right n m (castMatrix F)) := by
  simp only [suffixBasis, projectOff, cast_mat_sub, cast_mul, cast_inverse, cast_transpose,
    cast_left, cast_right]

theorem cast_prefixBasis (n m : ℕ) (F : QMat (n + m)) :
    castMatrix (prefixBasis n m F) = revDual (left n m (castMatrix F)) := by
  change flipCols (castMatrix (RationalGeometry.dualBasis (RationalGeometry.left n m F))) = _
  rw [RationalGeometry.cast_dualBasis, cast_left, revDual]

/-- Rational centers for the entire traversal. No radii, error bounds,
target sums or orthonormal coordinates are arguments of the algorithm. -/
def center (n m : ℕ) (F : QMat (n + m)) (c ξ : QV (n + m)) : List ℤ → ℚ :=
  let D := prefixBasis n m F
  let Y := suffixBasis n m F
  blockCenter (Dᵀ * D) (Dᵀ *ᵥ (-ξ))
    (blockCenter (Yᵀ * Y) (Yᵀ *ᵥ c) (fun _ => 0))

/-- Rational squared lengths in the order in which coordinates are fixed. -/
def axisSq (n m : ℕ) (F : QMat (n + m)) : List ℚ :=
  let D := prefixBasis n m F
  let Y := suffixBasis n m F
  blockSq (Dᵀ * D) ++ blockSq (Yᵀ * Y)

theorem suffix_cast_gram (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (c : QV (n + m)) :
    let Y := suffixBasis n m F
    let B := back n m (U * castMatrix F)
    castMatrix (Yᵀ * Y) = Bᵀ * B ∧
    castVec (Yᵀ *ᵥ c) = Bᵀ *ᵥ last n m (U *ᵥ castVec c) := by
  simp only [cast_mul, cast_mulVec, cast_transpose, cast_suffixBasis]
  exact suffix_gram hu hr (castVec c)

theorem prefix_cast_gram (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (ξ : QV (n + m)) :
    let D := prefixBasis n m F
    let R := dualR (front n m (U * castMatrix F))
    castMatrix (Dᵀ * D) = Rᵀ * R ∧
    castVec (Dᵀ *ᵥ (-ξ)) = Rᵀ *ᵥ ((-first n m (U *ᵥ castVec ξ)) ∘ Fin.rev) := by
  simp only [cast_mul, cast_mulVec, cast_transpose, cast_prefixBasis, cast_neg]
  exact prefix_gram hu hr (castVec ξ)

theorem center_eq (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (c ξ : QV (n + m)) :
    (fun z => (center n m F c ξ z : ℝ)) = thetaCenter n m hr (castVec c) (castVec ξ) := by
  obtain ⟨hD, hv⟩ := prefix_cast_gram n m hu hr ξ
  obtain ⟨hY, hw⟩ := suffix_cast_gram n m hu hr c
  dsimp only [center, thetaCenter, splitCenter]
  rw [blockCenter_eq (dualR_positive hr.front_pos) hD hv, blockCenter_eq hr.back_pos hY hw]
  simp

theorem axisSq_spec (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) :
    (∀ q ∈ axisSq n m F, 0 < q) ∧
    ExactBall.lengths (axisSq n m F) = order n m (U * castMatrix F) := by
  have hD := (prefix_cast_gram n m hu hr 0).1
  have hY := (suffix_cast_gram n m hu hr 0).1
  obtain ⟨hp, hd⟩ := blockSq_spec (dualR_positive hr.front_pos) hD
  obtain ⟨hq, hy⟩ := blockSq_spec hr.back_pos hY
  constructor
  · intro q h
    exact (List.mem_append.mp h).elim (hp q) (hq q)
  · dsimp only [axisSq]
    rw [show ∀ a b : List ℚ, ExactBall.lengths (a ++ b) =
        ExactBall.lengths a ++ ExactBall.lengths b from fun _ _ => List.map_append,
      hd, hy, dualR_lengths hr.front_pos, order, List.reverse_append]

theorem axisSq_pos (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) :
    ∀ q ∈ axisSq n m F, 0 < q := (axisSq_spec n m hu hr).1

theorem axisSq_eq (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) :
    ExactBall.lengths (axisSq n m F) = order n m (U * castMatrix F) :=
  (axisSq_spec n m hu hr).2

theorem order_pos (n m : ℕ) {R : Mat (n + m)} (hr : Positive R) :
    ∀ h ∈ order n m R, 0 < h := by
  have hp {k : ℕ} {T : Mat k} (ht : Positive T) : ∀ h ∈ lengths T, 0 < h := by
    intro h hh
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hh
    exact ht.diag i
  intro h hh
  exact (List.mem_append.mp (List.mem_reverse.mp hh)).elim (hp hr.back_pos h)
    (Enumeration.dual_pos (hp hr.front_pos) h)

private theorem ball_transport {s t : List ℝ} (he : s = t)
    (cs : List ℤ → ℝ) (hs : ∀ h ∈ s, 0 < h) (ht : ∀ h ∈ t, 0 < h) (R : ℝ) :
    (Precision.ball cs hs R).map (ExactBall.encode s) =
      (Precision.ball cs ht R).map (ExactBall.encode t) := by
  subst t
  rfl

/-- At every nonnegative rational squared radius, the integer-list
traversal returns exactly the geometric closed ball, including ties. -/
theorem ball_eq (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (c ξ : QV (n + m))
    {B : ℚ} (hB : 0 ≤ B) :
    ExactBall.rationalBall (center n m F c ξ) (axisSq n m F) B =
      (Precision.ball (thetaCenter n m hr (castVec c) (castVec ξ)) (order_pos n m hr)
        (Real.sqrt B)).map (ExactBall.encode (order n m (U * castMatrix F))) := by
  rw [ExactBall.rationalBall_eq _ (axisSq_pos n m hu hr) hB, center_eq n m hu hr]
  exact ball_transport (axisSq_eq n m hu hr) _ _ _ _

/-- The same equality for the count of all internal and terminal nodes. -/
theorem visits_eq (n m : ℕ) {F : QMat (n + m)} {U : Mat (n + m)}
    (hu : Uᵀ * U = 1) (hr : Positive (U * castMatrix F)) (c ξ : QV (n + m))
    {B : ℚ} (hB : 0 ≤ B) :
    ExactBall.rationalVisits (center n m F c ξ) (axisSq n m F) B =
      Enumeration.visits (ExactBall.choices (thetaCenter n m hr (castVec c) (castVec ξ))
        (order n m (U * castMatrix F)) (Real.sqrt B)) (order n m (U * castMatrix F)) [] := by
  rw [ExactBall.rationalVisits_eq _ (axisSq_pos n m hu hr) hB, center_eq n m hu hr,
    axisSq_eq n m hu hr]

end Split
end DLog.RationalCenters
