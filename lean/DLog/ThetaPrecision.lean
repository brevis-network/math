import DLog.PrefixVolume
import DLog.SplitGeometry

/-!
# Two Poisson transformations and the finite-precision result

The geometric input is an integer unimodular basis change, an orthogonal
triangularization and a reduction trace realizing the two ordered lists
of orthogonal lengths. No identity of infinite sums is assumed. The final
rounding model is mathematical and does not assert a machine-time bound.
-/

namespace DLog.Precision

open Matrix Finset Triangular

noncomputable section

variable {b D J m n k l : ℕ}

theorem realMatrix_det_ne_zero {M : Matrix (Fin D) (Fin D) ℤ} (hm : IsUnit M.det) :
    (realMatrix M).det ≠ 0 := by
  have h := Int.cast_det (R := ℝ) M
  change (M.det : ℝ) = (realMatrix M).det at h
  rw [← h]
  exact_mod_cast hm.ne_zero

theorem latticePoint_change (F : Mat D) (M : Matrix (Fin D) (Fin D) ℤ)
    (c : V D) (z : Z D) :
    Poisson.latticePoint (F * realMatrix M) c z =
      Poisson.latticePoint F c (M *ᵥ z) := by
  have hc : (fun i => ((M *ᵥ z) i : ℝ)) = realMatrix M *ᵥ (fun i => (z i : ℝ)) :=
    funext (RingHom.map_mulVec (Int.castRingHom ℝ) M z)
  rw [Poisson.latticePoint, Poisson.latticePoint, hc, Matrix.mulVec_mulVec]

theorem unimodular_range (F : Mat D) {M : Matrix (Fin D) (Fin D) ℤ}
    (hm : IsUnit M.det) (c : V D) :
    Set.range (Poisson.latticePoint (F * realMatrix M) c) =
      Set.range (Poisson.latticePoint F c) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨M *ᵥ z, (latticePoint_change F M c z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨M⁻¹ *ᵥ z, ?_⟩
    rw [latticePoint_change, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hm, Matrix.one_mulVec]

/-- The first transform expressed in the new integer basis. -/
def changedBasis (A : Matrix (Fin m) (Fin n) ℝ) (W : Fin (m + n) → ℝ)
    (r : Fin D ≃ Fin m ⊕ Fin n) (M : Matrix (Fin D) (Fin D) ℤ) : Mat D :=
  (WindowTheta.basis A W).submatrix r r * realMatrix M

/-- A realized split of a particular product. The trace records the front
and back lengths in the order used by the triangular energy calculation. -/
structure Frame (A : Matrix (Fin m) (Fin n) ℝ) (W : Fin (m + n) → ℝ) where
  k : ℕ
  l : ℕ
  order : Fin (k + l) ≃ Fin m ⊕ Fin n
  M : Matrix (Fin (k + l)) (Fin (k + l)) ℤ
  unimodular : IsUnit M.det
  U : Mat (k + l)
  orthogonal : Uᵀ * U = 1
  triangular : Positive (U * changedBasis A W order M)
  space : Type*
  reduction : Enumeration.Reduction space
  input : space
  steps : ℕ
  run : Enumeration.Run reduction input steps
    (SplitGeometry.lengths (front k l (U * changedBasis A W order M)))
    (SplitGeometry.lengths (back k l (U * changedBasis A W order M)))

namespace Frame

variable {A : Matrix (Fin m) (Fin n) ℝ} {W : Fin (m + n) → ℝ} (H : Frame A W)

def basis := changedBasis A W H.order H.M
def left := SplitGeometry.lengths (front H.k H.l (H.U * H.basis))
def right := SplitGeometry.lengths (back H.k H.l (H.U * H.basis))
def volume := (front H.k H.l (H.U * H.basis)).det
abbrev Point := Enumeration.Coeff (H.right ++ Enumeration.dual H.left).reverse

theorem dim : (H.reduction.input H.input).length = m + n := by
  have hd : H.k + H.l = m + n := by simpa using Fintype.card_congr H.order
  rw [← H.run.rank_volume.1]
  simpa only [SplitGeometry.lengths, List.length_append, List.length_ofFn] using hd

theorem basis_ne : H.basis.det ≠ 0 := by
  have h : (H.U * H.basis).det ≠ 0 := H.triangular.det_pos.ne'
  rw [det_mul] at h
  exact right_ne_zero_of_mul h

/-- Translation and modulation in the row order of the reduced basis. -/
def shift (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) : V (H.k + H.l) :=
  WindowTheta.shift c W a ∘ H.order

def frequency (a : Fin (m + n) → ℝ) : V (H.k + H.l) :=
  WindowTheta.frequency m n W a ∘ H.order

/-- Decode enumeration coordinates as the suffix representative and the
integer coordinates in the unreversed dual prefix. -/
def coeffEquiv : H.Point ≃ Z H.l × Z H.k :=
  SplitGeometry.thetaEquiv H.k H.l H.triangular

/-- The triangular recursion computes the next center from the already
assigned suffix. The same recursion supplies the coefficient ordering. -/
def center (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) : List ℤ → ℝ :=
  SplitGeometry.thetaCenter H.k H.l H.triangular (H.shift c a) (H.frequency a)

/-- Evaluate both dot products in the orthogonal frame, including the
interaction of the dual prefix and the projected representative. -/
def phase (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) : H.Point → ℂ :=
  SplitGeometry.thetaPhase H.k H.l H.triangular (H.shift c a) (H.frequency a)

theorem phase_eq (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (p : H.Point) :
    H.phase c a p = SplitGeometry.splitPhase H.k H.l (H.U * H.basis)
      (H.U *ᵥ H.shift c a) (H.U *ᵥ H.frequency a) (H.coeffEquiv p) := rfl

theorem phase_norm (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (p : H.Point) :
    ‖H.phase c a p‖ = 1 :=
  SplitGeometry.thetaPhase_norm H.k H.l H.triangular (H.shift c a) (H.frequency a) p

theorem energy_eq (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (p : H.Point) :
    Enumeration.energy (H.center c a) (H.right ++ Enumeration.dual H.left).reverse [] p =
      SplitGeometry.splitSq (front H.k H.l (H.U * H.basis)) (back H.k H.l (H.U * H.basis))
        (last H.k H.l (H.U *ᵥ H.shift c a)) (first H.k H.l (H.U *ᵥ H.frequency a))
        (H.coeffEquiv p) :=
  SplitGeometry.thetaEnergy_eq H.k H.l H.triangular (H.shift c a) (H.frequency a) p

theorem theta_eq (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) :
    Poisson.theta H.basis (H.shift c a) (H.frequency a) = (H.volume : ℂ)⁻¹ *
      ∑' p, (Real.exp (-Real.pi * Enumeration.energy (H.center c a)
        (H.right ++ Enumeration.dual H.left).reverse [] p) : ℂ) * H.phase c a p :=
  SplitGeometry.theta_explicit H.k H.l H.basis_ne H.orthogonal H.triangular
    (H.shift c a) (H.frequency a)

def gaussian (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (p : H.Point) : ℂ :=
  (Real.exp (-Real.pi * Enumeration.energy (H.center c a)
    (H.right ++ Enumeration.dual H.left).reverse [] p) : ℂ)

def data (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (f : ℂ → ℂ) : LatticeData (m + n) where
  space := H.space
  reduction := H.reduction
  input := H.input
  steps := H.steps
  left := H.left
  right := H.right
  run := H.run
  dim := H.dim
  center := H.center c a
  det := WindowTheta.det m n W
  recip := (H.volume : ℂ)⁻¹
  phase := H.phase c a
  recipApprox := f ((H.volume : ℂ)⁻¹)
  gaussApprox p := f (H.gaussian c a p)
  phaseApprox p := f (H.phase c a p)

/-- The enumerated points correspond exactly to coefficient pairs in the
closed ball of the orthogonal split. -/
theorem mem_points_iff (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (f : ℂ → ℂ)
    (R : ℝ) (p : H.Point) :
    p ∈ (H.data c a f).points R ↔
      SplitGeometry.splitSq (front H.k H.l (H.U * H.basis)) (back H.k H.l (H.U * H.basis))
        (last H.k H.l (H.U *ᵥ H.shift c a)) (first H.k H.l (H.U *ᵥ H.frequency a))
        (H.coeffEquiv p) ≤ R ^ 2 := by
  rw [← H.energy_eq]
  exact mem_ball (H.center c a) H.run.order.2 R p

/-- Each point used by the evaluator has exactly the Gaussian and the
phase of its corresponding partial Poisson summand. -/
theorem data_term (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (f : ℂ → ℂ) (p : H.Point) :
    (H.data c a f).gauss p * (H.data c a f).phase p =
      orderedTerm H.k H.l (H.U * H.basis) (H.U *ᵥ H.shift c a) (H.U *ᵥ H.frequency a)
        (H.coeffEquiv p) :=
  (SplitGeometry.thetaTerm_eq H.k H.l H.triangular (H.shift c a) (H.frequency a) p).symm

/-- Both transformations combined for a single Gaussian. -/
theorem value_eq (hW : ∀ i, 0 < W i) (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (f : ℂ → ℂ) :
    (WindowTheta.det m n W : ℂ) * WindowTheta.value A c W a = (H.data c a f).value := by
  rw [WindowTheta.value_eq_reduced A c W a hW H.order H.basis
    (unimodular_range _ H.unimodular _)]
  change _ * Poisson.theta H.basis (H.shift c a) (H.frequency a) = _
  rw [H.theta_eq, ← mul_assoc]
  rfl

end Frame

/-- A concrete mathematical dyadic model for the three approximate factors.
One extra binary place absorbs the two componentwise rounding errors. -/
def roundFactor (ℓ : ℕ) := rounded (128 * ℓ + 1)

theorem roundFactor_error (ℓ : ℕ) (z : ℂ) :
    ‖z - roundFactor ℓ z‖ ≤ eps (128 * ℓ) := by
  refine (rounded_error _ _).le.trans_eq ?_
  rw [eps, pow_succ, eps]
  ring

section Active

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ} {B : ℕ} {R : ℝ}

/-- Only products retained by the sparse truncation need geometric data. -/
abbrev Active (b J : ℕ) (L : Fin D → ℕ) := ↥(Box.products b J L)

theorem product_accuracy (hb : 4 ≤ b) (hD : m + n ≤ 2 * b)
    (hB : 1 ≤ B) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |A i j| ≤ 1) (p : Active b J L) (H : Frame A (Box.width L p.val))
    (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (f : ℂ → ℂ)
    (hf : ∀ z, ‖z - f z‖ ≤ eps (128 * bits b (m + n))) (R : ℝ) :
    (H.data c a f).Accuracy (bits b (m + n)) R where
  phase_le q := (H.phase_norm c a q).le
  det_le := det_width_le hb hL hvol p.property
  recip_le := box_recip_le hb hD hB hbudget hL hmax p.property ha H.order H.M
    (realMatrix_det_ne_zero H.unimodular) H.orthogonal H.triangular
  recip_error := hf _
  gauss_error _ _ := hf _
  phase_error _ _ := hf _

def thetaExpansion (z : Fin (m + n) → ℤ) (c : Fin n → ℝ)
    (H : ∀ p : Active b J L, Frame A (Box.width L p.val)) (R : ℝ) (f : ℂ → ℂ) :=
  latticeExpansion (Box.products b J L).attach (fun p => Box.coeff b p.val)
    (fun p => (H p).data c (Box.center b z L p.val) f) R

theorem theta_window (z : Fin (m + n) → ℤ) (c : Fin n → ℝ) (hL : ∀ i, 0 < L i)
    (H : ∀ p : Active b J L, Frame A (Box.width L p.val)) (R : ℝ) (f : ℂ → ℂ) :
    (thetaExpansion z c H R f).window =
      ∑' x, WindowTheta.phase A c x * Box.weight b J z L x := by
  rw [thetaExpansion, lattice_window, WindowTheta.window_eq_theta b J z L hL A c]
  conv_rhs => rw [← sum_attach]
  refine sum_congr rfl fun p _ => ?_
  exact congrArg (Box.coeff b p.val * ·)
    ((H p).value_eq (Box.width_pos L hL p.val) c (Box.center b z L p.val) f).symm

theorem theta_estimates (hb : 4 ≤ b) (hmin : 2 ≤ m + n) (hD : m + n ≤ 2 * b)
    (hB : 1 ≤ B) (hBmax : B ≤ 2 ^ b) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b (m + n) : ℝ))
    (ha : ∀ i j, |A i j| ≤ 1) (z : Fin (m + n) → ℤ) (c : Fin n → ℝ)
    (H : ∀ p : Active b J L, Frame A (Box.width L p.val)) (f : ℂ → ℂ)
    (hf : ∀ t, ‖t - f t‖ ≤ eps (128 * bits b (m + n))) :
    (thetaExpansion z c H R f).Estimates (m + n) (bits b (m + n)) R := by
  have hx (i) := (hmax i).trans hBmax
  unfold thetaExpansion
  refine lattice_estimates hmin hD hR hr _ _ _ ?_ ?_ ?_
  · rw [card_attach]
    exact (Box.products_card_le hb J L hx).trans (expansion_bound _ _)
  · rw [sum_attach _ (fun p => ‖Box.coeff b p‖)]
    refine (Box.coeff_mass_le hb J L hx).trans ?_
    exact_mod_cast expansion_bound b (m + n)
  · exact fun p _ => product_accuracy hb hD hB hbudget hL hmax hvol ha p (H p) c _ f hf R

/-- An evaluator may supply any complex approximation meeting the factor
tolerance. The final integer accumulation is fixed by `Expansion.output`. -/
theorem theta_output_error_lt (hb : 4 ≤ b) (hmin : 2 ≤ m + n) (hD : m + n ≤ 2 * b)
    (hJ : 0 < J) (hcut : 64 * b < 2 ^ J * Box.basePrecision b)
    (hB : 1 ≤ B) (hBmax : B ≤ 2 ^ b) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b (m + n) : ℝ))
    (ha : ∀ i j, |A i j| ≤ 1) (z : Fin (m + n) → ℤ) (c : Fin n → ℝ)
    (H : ∀ p : Active b J L, Frame A (Box.width L p.val)) (f : ℂ → ℂ)
    (hf : ∀ t, ‖t - f t‖ ≤ eps (128 * bits b (m + n))) :
    ‖(thetaExpansion z c H R f).output (bits b (m + n)) -
      ∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)), WindowTheta.phase A c x‖ <
      (1 / 2 : ℝ) ^ (20 * b) :=
  box_output_error_lt hb hD hJ hcut z L hL (fun i => (hmax i).trans hBmax) hvol
    (WindowTheta.phase A c) (fun x => (WindowTheta.phase_norm A c x).le) hr
    (theta_estimates hb hmin hD hB hBmax hbudget hL hmax hvol hR hr ha z c H f hf)
    (theta_window z c hL H R f)

def radius (b D : ℕ) := Real.sqrt (64 * (bits b D : ℝ))

/-- The complete two-transform box estimate with the prescribed radius
and componentwise dyadic approximations. -/
theorem dyadic_box_error_lt (hb : 4 ≤ b) (hmin : 2 ≤ m + n) (hD : m + n ≤ 2 * b)
    (hJ : 0 < J) (hcut : 64 * b < 2 ^ J * Box.basePrecision b)
    (hB : 1 ≤ B) (hBmax : B ≤ 2 ^ b) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |A i j| ≤ 1) (z : Fin (m + n) → ℤ) (c : Fin n → ℝ)
    (H : ∀ p : Active b J L, Frame A (Box.width L p.val)) :
    let ℓ := bits b (m + n)
    ‖(thetaExpansion z c H (radius b (m + n)) (roundFactor ℓ)).output ℓ -
      ∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)), WindowTheta.phase A c x‖ <
      (1 / 2 : ℝ) ^ (20 * b) :=
  theta_output_error_lt hb hmin hD hJ hcut hB hBmax hbudget hL hmax hvol
    (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)) ha z c H _ (roundFactor_error _)

end Active

end
end DLog.Precision
