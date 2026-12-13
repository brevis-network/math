import DLog.HKZOracle
import DLog.SplitGeometry

/-!
# Realizing the alternating reduction trace by integral basis changes

The state records the positive QR matrix for the current projected lattice.
A recursive result for a reversed dual prefix is returned to the original
orientation and extended by the identity on the retained suffix.
-/

noncomputable section

namespace DLog.Realization

open Matrix DLog.Triangular DLog.Segment
open DLog.SplitGeometry (dualR dualR_positive dualR_lengths)

variable {n m : ℕ}

/-- The active rank and the basis in its own orthonormal coordinates. -/
structure State where
  rank : ℕ
  basis : Mat rank
  pos : Positive basis

theorem castMat_one : castMat (1 : ZMat n) = 1 :=
  map_one (Int.castRingHom ℝ).mapMatrix

theorem castMat_mul (M N : ZMat n) : castMat (M * N) = castMat M * castMat N :=
  Matrix.map_mul

theorem castMat_inv {M : ZMat n} (hM : IsUnit M) : castMat M⁻¹ = (castMat M)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← castMat_mul, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), castMat_one]

/-- Left orthogonal transformations change the ambient coordinates. Right
unimodular transformations change the lattice basis. -/
def Transforms (A B : Mat n) : Prop :=
  ∃ (M : ZMat n) (U : Mat n), IsUnit M ∧ Uᵀ * U = 1 ∧ B = U * (A * castMat M)

theorem Transforms.refl (A : Mat n) : Transforms A A :=
  ⟨1, 1, isUnit_one, by simp, by simp [castMat_one]⟩

theorem Transforms.trans {A B C : Mat n} (hab : Transforms A B) (hbc : Transforms B C) :
    Transforms A C := by
  obtain ⟨M, U, hm, hu, rfl⟩ := hab
  obtain ⟨N, V, hn, hv, rfl⟩ := hbc
  refine ⟨M * N, V * U, hm.mul hn, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hv, Matrix.one_mul, hu]
  · simp only [castMat_mul, Matrix.mul_assoc]

theorem Transforms.abs_det {A B : Mat n} (h : Transforms A B) : |B.det| = |A.det| := by
  obtain ⟨M, U, hm, hu, rfl⟩ := h
  have hU : |U.det| = 1 := by
    have hdet := congrArg Matrix.det hu
    rw [det_mul, det_transpose, det_one] at hdet
    exact (abs_eq_iff_mul_self_eq (a := U.det) (b := 1)).mpr (by rw [hdet, one_mul]) |>.trans abs_one
  have hM : |(castMat M).det| = 1 := by
    have he : (M.det : ℝ) = (castMat M).det := Int.cast_det M
    rw [← he, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp ((isUnit_iff_isUnit_det M).mp hm)]
    simp
  rw [det_mul, det_mul, abs_mul, abs_mul, hM, hU, mul_one, one_mul]

theorem dualR_mul (A B : Mat n) : dualR (A * B) = dualR A * dualR B := by
  rw [dualR, transpose_mul, Matrix.mul_inv_rev]
  exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm

theorem dualR_orthogonal {U : Mat n} (hu : Uᵀ * U = 1) :
    (dualR U)ᵀ * dualR U = 1 := by
  rw [dualR, inv_eq_right_inv hu, transpose_submatrix]
  change (Uᵀ.submatrix Fin.rev Fin.revPerm) * (U.submatrix Fin.revPerm Fin.rev) = _
  rw [submatrix_mul_equiv, hu, submatrix_one Fin.rev Fin.revPerm.injective]

private theorem dualR_integral {M : ZMat n} (hm : IsUnit M) :
    ∃ N : ZMat n, IsUnit N ∧ dualR (castMat M) = castMat N := by
  have ht : IsUnit Mᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det M).mp hm
  refine ⟨((Mᵀ)⁻¹).submatrix Fin.revPerm Fin.revPerm, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self]
    exact isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det _).mp ht)
  · rw [dualR, show (castMat M)ᵀ = castMat Mᵀ by rfl, ← castMat_inv ht]
    rfl

/-- Conjugate the inverse transpose of the integer transformation by reversal
to return a change of dual basis to the primal side. -/
theorem Transforms.dual {A B : Mat n} (h : Transforms A B) :
    Transforms (dualR A) (dualR B) := by
  obtain ⟨M, U, hm, hu, rfl⟩ := h
  obtain ⟨N, hn, he⟩ := dualR_integral hm
  exact ⟨N, dualR U, hn, dualR_orthogonal hu, by rw [dualR_mul, dualR_mul, he]⟩

section Blocks

variable {K : Type} [CommRing K]

def pack (P : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin m) K)
    (Q : Matrix (Fin m) (Fin m) K) : Matrix (Fin (n + m)) (Fin (n + m)) K :=
  (fromBlocks P X 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem pack_mul (P P' : Matrix (Fin n) (Fin n) K)
    (X X' : Matrix (Fin n) (Fin m) K) (Q Q' : Matrix (Fin m) (Fin m) K) :
    pack P X Q * pack P' X' Q' = pack (P * P') (P * X' + X * Q') (Q * Q') := by
  unfold pack
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp

def extend (m : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + m)) (Fin (n + m)) K := pack M 0 1

theorem extend_unit {M : ZMat n} (hm : IsUnit M) (m : ℕ) : IsUnit (extend m M) := by
  rw [isUnit_iff_isUnit_det, extend, pack, det_submatrix_equiv_self, det_fromBlocks_zero₂₁,
    det_one, mul_one]
  exact (isUnit_iff_isUnit_det _).mp hm

theorem extend_orthogonal {U : Mat n} (hu : Uᵀ * U = 1) (m : ℕ) :
    (extend m U)ᵀ * extend m U = 1 := by
  unfold extend pack
  rw [transpose_submatrix, fromBlocks_transpose, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [transpose_zero, transpose_one, hu, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.one_mul, fromBlocks_one]
  exact submatrix_one _ finSumFinEquiv.symm.injective

theorem extend_cast (M : ZMat n) (m : ℕ) :
    castMat (extend m M) = extend m (castMat M) := by
  change ((fromBlocks M (0 : Matrix (Fin n) (Fin m) ℤ) 0 1).map
    (Int.castRingHom ℝ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

theorem pack_of_positive {A : Mat (n + m)} (h : Positive A) :
    pack (front n m A) (cross n m A) (back n m A) = A := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [pack, front, cross, back]
  symm
  apply h.upper
  simp only [id_eq, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem pack_positive {P : Mat n} {Q : Mat m} (hp : Positive P) (hq : Positive Q)
    (X : Matrix (Fin n) (Fin m) ℝ) : Positive (pack P X Q) := by
  constructor
  · intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp [pack] <;> simp only [id_eq, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij
    · exact hp.upper hij
    · omega
    · apply hq.upper
      simp only [id_eq, Fin.lt_def]
      omega
  · intro i
    cases i using Fin.addCases <;> simp [pack, hp.diag, hq.diag]

theorem pack_front (P : Mat n) (X : Matrix (Fin n) (Fin m) ℝ) (Q : Mat m) :
    front n m (pack P X Q) = P := by
  ext i j
  simp [front, pack]

theorem pack_back (P : Mat n) (X : Matrix (Fin n) (Fin m) ℝ) (Q : Mat m) :
    back n m (pack P X Q) = Q := by
  ext i j
  simp [back, pack]

/-- Extend both transformations by the identity on the suffix. The upper-right
block may change, but the suffix matrix itself is retained. -/
theorem Transforms.leading {A : Mat (n + m)} {B : Mat n} (ha : Positive A)
    (h : Transforms (front n m A) B) (hb : Positive B) :
    ∃ C : Mat (n + m), Transforms A C ∧ Positive C ∧
      front n m C = B ∧ back n m C = back n m A := by
  obtain ⟨M, U, hm, hu, hB⟩ := h
  refine ⟨pack B (U * cross n m A) (back n m A), ?_,
    pack_positive hb ha.back_pos _, pack_front .., pack_back ..⟩
  refine ⟨extend m M, extend m U, extend_unit hm m, extend_orthogonal hu m, ?_⟩
  rw [extend_cast]
  conv_rhs => rw [← pack_of_positive ha]
  simp [extend, pack_mul, hB]

end Blocks

/-- A list realized by a transformed basis in positive QR coordinates. -/
def Fits (A : Mat n) (w : List ℝ) : Prop :=
  ∃ B : Mat n, Transforms A B ∧ Positive B ∧ lengths B = w

theorem Transforms.fits {A B : Mat n} {w : List ℝ} (h : Transforms A B) (hw : Fits B w) :
    Fits A w := by
  obtain ⟨C, hc, hp, hl⟩ := hw
  exact ⟨C, h.trans hc, hp, hl⟩

/-- Take the reversed dual of the requested leading block. The fallback can
never occur at a prefix selected by the reduction trace. -/
def dualPrefix {A : Mat n} (h : Positive A) (k : ℕ) : State :=
  if hk : k ≤ n then
    let f := Fin.castLE hk
    let P := A.submatrix f f
    have hp : Positive P := ⟨fun {_ _} hij => h.upper (show f _ < f _ from hij),
      fun i => h.diag (f i)⟩
    ⟨k, dualR P, dualR_positive hp⟩
  else ⟨n, A, h⟩

theorem dualPrefix_split {A : Mat (n + m)} (h : Positive A) :
    dualPrefix h n = ⟨n, dualR (front n m A), dualR_positive h.front_pos⟩ := by
  rw [dualPrefix, dif_pos (Nat.le_add_right n m)]
  rfl

theorem dualPrefix_lengths {A : Mat n} (h : Positive A) {p : List ℝ}
    (hp : p <+: lengths A) :
    lengths (dualPrefix h p.length).basis = Enumeration.dual p := by
  obtain ⟨s, hs⟩ := hp
  have hn : n = p.length + s.length := by rw [← lengths_length A, ← hs, List.length_append]
  subst n
  have he := List.append_inj_left ((lengths_split A).symm.trans hs.symm) (lengths_length _)
  rw [dualPrefix_split]
  exact (dualR_lengths h.front_pos).trans (congrArg Enumeration.dual he)

/-- A changed basis on the reversed dual prefix lifts to a unimodular
transformation of the entire original basis, preserving the suffix lengths. -/
private theorem lift_prefix {A : Mat n} (ha : Positive A) {p s w : List ℝ}
    (he : lengths A = p ++ s) (hw : Fits (dualPrefix ha p.length).basis w) :
    Fits A (Enumeration.dual w ++ s) := by
  have hn : n = p.length + s.length := by rw [← lengths_length A, he, List.length_append]
  subst n
  rw [dualPrefix_split] at hw
  change Fits (dualR (front p.length s.length A)) w at hw
  obtain ⟨B, hB, hb, hl⟩ := hw
  have ht := hB.dual
  rw [SplitGeometry.dualR_involutive ha.front_pos] at ht
  obtain ⟨C, hc, hpos, hf, hback⟩ := ht.leading ha (dualR_positive hb)
  have hs := List.append_inj_right ((lengths_split A).symm.trans he) (lengths_length _)
  refine ⟨C, hc, hpos, ?_⟩
  rw [lengths_split, hf, hback, hs]
  exact congrArg (· ++ s) ((dualR_lengths hb).trans (congrArg Enumeration.dual hl))

private theorem reduced_exists (oracle : HKZOracle) (a : State) :
    ∃ B : Mat a.rank, Transforms a.basis B ∧ Positive B ∧ ProjectedShortest B := by
  obtain ⟨M, U, hm, hu, hp, hk⟩ := oracle a.basis a.pos.det_pos.ne'
  exact ⟨_, ⟨M, U, hm, hu, rfl⟩, hp, hk⟩

private def reduced (oracle : HKZOracle) (a : State) : Mat a.rank :=
  (reduced_exists oracle a).choose

private theorem reduced_spec (oracle : HKZOracle) (a : State) :
    Transforms a.basis (reduced oracle a) ∧ Positive (reduced oracle a) ∧
      ProjectedShortest (reduced oracle a) :=
  (reduced_exists oracle a).choose_spec

/-- The abstract trace is instantiated by actual QR matrices, with one
choice of an exact reduced basis for each state. -/
def procedure (oracle : HKZOracle) : Enumeration.Reduction State where
  input a := lengths a.basis
  hkz a := lengths (reduced oracle a)
  next a k := dualPrefix (reduced_spec oracle a).2.1 k
  pos a := lengths_pos (reduced_spec oracle a).2.1
  rank a := (lengths_length (reduced oracle a)).trans (lengths_length a.basis).symm
  volume a := by
    obtain ⟨h, hp, _⟩ := reduced_spec oracle a
    rw [lengths_prod hp, lengths_prod a.pos]
    simpa only [abs_of_pos hp.det_pos, abs_of_pos a.pos.det_pos] using h.abs_det
  segment a := segment_bound (reduced_spec oracle a).2.1 (reduced_spec oracle a).2.2
  next_input a _ hp := dualPrefix_lengths (reduced_spec oracle a).2.1 hp

/-- Every completed trace lifts to a single pair of basis and frame changes. -/
theorem run_fits {oracle : HKZOracle} {a : State} {steps : ℕ} {u v : List ℝ}
    (h : Enumeration.Run (procedure oracle) a steps u v) : Fits a.basis (u ++ v) := by
  apply h.lift (P := fun x w => Fits x.basis w)
  · exact fun x hx => ⟨x.basis, .refl _, x.pos, hx⟩
  · intro x p s w he hw
    exact (reduced_spec oracle x).1.fits (lift_prefix (reduced_spec oracle x).2.1 he hw)

/-- Start in the QR frame of any nonsingular basis, and combine the changes
of frame and integer bases made along the entire alternating trace. -/
theorem realization (oracle : HKZOracle) (F : Mat n) (hf : F.det ≠ 0) :
    ∃ (a : State) (steps : ℕ) (u v : List ℝ) (M : ZMat n) (U : Mat n),
      ((procedure oracle).input a).length = n ∧ steps ≤ n + 1 ∧
      Enumeration.Run (procedure oracle) a steps u v ∧
      IsUnit M ∧ Uᵀ * U = 1 ∧ Positive (U * (F * castMat M)) ∧
      lengths (U * (F * castMat M)) = u ++ v := by
  obtain ⟨Q, hq, hqr⟩ := triangularize hf
  let a : State := ⟨n, Q * F, hqr⟩
  have hdim : ((procedure oracle).input a).length = n := lengths_length a.basis
  obtain ⟨steps, u, v, h⟩ := Enumeration.run_exists (procedure oracle) a
  have hi : Transforms F (Q * F) := ⟨1, Q, isUnit_one, hq, by rw [castMat_one, Matrix.mul_one]⟩
  obtain ⟨B, hb, hp, hl⟩ := hi.fits (run_fits h)
  obtain ⟨M, U, hm, hu, rfl⟩ := hb
  exact ⟨a, steps, u, v, M, U, hdim, by simpa only [hdim] using h.steps_le,
    h, hm, hu, hp, hl⟩

/-- Express the output in a dimension split matching the ordered partial
Poisson formula. The two lists in the trace are the actual diagonal lengths
of the leading and trailing blocks. -/
theorem realization_split (oracle : HKZOracle) (F : Mat n) (hf : F.det ≠ 0) :
    ∃ (k l : ℕ) (e : n = k + l) (M : ZMat (k + l)) (U : Mat (k + l))
      (G : Enumeration.Reduction State) (a : State) (steps : ℕ),
      let R := U * (cast (congrArg Mat e) F * castMat M)
      IsUnit M ∧ Uᵀ * U = 1 ∧ Positive R ∧
      Enumeration.Run G a steps (lengths (front k l R)) (lengths (back k l R)) := by
  obtain ⟨a, steps, u, v, M, U, hd, _, h, hm, hu, hp, hl⟩ := realization oracle F hf
  have hn : n = u.length + v.length := by
    rw [← hd, ← h.rank_volume.1, List.length_append]
  clear hd
  subst n
  have he := (lengths_split (n := u.length) (m := v.length) (U * (F * castMat M))).symm.trans hl
  obtain ⟨h₁, h₂⟩ := List.append_inj he (lengths_length _)
  refine ⟨u.length, v.length, rfl, M, U, procedure oracle, a, steps, hm, hu, hp, ?_⟩
  simpa only [cast_eq, h₁, h₂] using h

end DLog.Realization
