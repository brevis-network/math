import DLog.ThetaPrecision
import DLog.Exponentials
import DLog.RationalProducts
import DLog.RationalGeometry

/-!
# Rational scalar evaluations in the actual enumeration frame

The block basis, shift and modulation are formed over the rationals before
applying the frame's integer change of basis. Rational Gram determinants,
energies and angles supply the three inputs to the scalar approximations.
-/

namespace DLog.RationalFrame

open Matrix Finset Precision
open RationalGeometry (QCols QMat QV castMatrix castVec gram energy angle)

noncomputable section

variable {b J m n B : ℕ}

/-- Reorder both axes of the block basis, then apply the integer column change. -/
def basis (A : QCols m n) (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) : QMat (H.k + H.l) :=
  (RationalProducts.basis A (RationalProducts.width L p)).submatrix H.order H.order *
    H.M.map (Int.castRingHom ℚ)

def shift (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ) (c : QV n)
    (p : Box.ProductIndex (m + n) J) {A : Matrix (Fin m) (Fin n) ℝ}
    (H : Frame A (Box.width L p)) : QV (H.k + H.l) :=
  RationalProducts.shift c (RationalProducts.width L p) (RationalProducts.center b z L p) ∘ H.order

def frequency (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (p : Box.ProductIndex (m + n) J) {A : Matrix (Fin m) (Fin n) ℝ}
    (H : Frame A (Box.width L p)) : QV (H.k + H.l) :=
  RationalProducts.frequency m n (RationalProducts.width L p)
    (RationalProducts.center b z L p) ∘ H.order

theorem basis_eq (A : QCols m n) (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    H.basis = castMatrix (basis A L p H) := by
  rw [Frame.basis, changedBasis, basis, RationalGeometry.cast_mul,
    ← RationalProducts.cast_basis_product]
  congr 1

theorem shift_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    H.shift (castVec c) (Box.center b z L p) = castVec (shift b z L c p H) := by
  exact congrArg (fun x => x ∘ H.order) (RationalProducts.cast_shift_product c b z L p).symm

theorem frequency_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    H.frequency (Box.center b z L p) = castVec (frequency b z L p H) := by
  exact congrArg (fun x => x ∘ H.order)
    (RationalProducts.cast_frequency_product m n b z L p).symm

/-- Exact data and the original affine shifts of one product. -/
def data (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) : LatticeData (m + n) :=
  H.data (castVec c) (Box.center b z L p) id

theorem det_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    (data b z L A c p H).det = (RationalProducts.det m n (RationalProducts.width L p) : ℂ) := by
  change (WindowTheta.det m n (Box.width L p) : ℂ) = _
  rw [← RationalProducts.cast_det_product, Complex.ofReal_ratCast]

theorem gram_pos (A : QCols m n) (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    0 < gram H.k H.l (basis A L p H) :=
  RationalGeometry.gram_pos_of_cast H.k H.l H.orthogonal H.triangular (basis_eq A L p H)

theorem volume_eq (A : QCols m n) (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    H.volume = Real.sqrt (gram H.k H.l (basis A L p H) : ℝ) :=
  RationalGeometry.volume_eq_of_cast H.k H.l H.orthogonal H.triangular (basis_eq A L p H)

theorem recip_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    (data b z L A c p H).recip =
      (((Real.sqrt (gram H.k H.l (basis A L p H) : ℝ))⁻¹ : ℝ) : ℂ) := by
  change (H.volume : ℂ)⁻¹ = _
  rw [volume_eq A L p H, Complex.ofReal_inv]

/-- The rational energy is the squared length used at the enumeration leaf. -/
theorem energy_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) (q : H.Point) :
    Enumeration.energy (data b z L A c p H).center
      (H.right ++ Enumeration.dual H.left).reverse [] q =
      (energy H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H)
        (H.coeffEquiv q) : ℝ) :=
  (H.energy_eq (castVec c) (Box.center b z L p) q).trans
    (RationalGeometry.splitSq_eq_of_cast H.k H.l H.orthogonal H.triangular (basis_eq A L p H)
      (shift_eq b z L A c p H) (frequency_eq b z L A p H) (H.coeffEquiv q))

theorem gauss_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) (q : H.Point) :
    (data b z L A c p H).gauss q = (Real.exp (-Real.pi *
      (energy H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H)
        (H.coeffEquiv q) : ℝ)) : ℂ) := by
  rw [← energy_eq b z L A c p H q]
  rfl

/-- Both projected dot products are included in the rational angle. -/
theorem phase_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) (q : H.Point) :
    (data b z L A c p H).phase q = Complex.exp (2 * Real.pi * Complex.I *
      (angle H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H)
        (H.coeffEquiv q) : ℂ)) :=
  (H.phase_eq (castVec c) (Box.center b z L p) q).trans
    (RationalGeometry.splitPhase_eq_of_cast H.k H.l H.orthogonal H.triangular (basis_eq A L p H)
      (shift_eq b z L A c p H) (frequency_eq b z L A p H) (H.coeffEquiv q))

/-- Evaluate the reciprocal covolume, Gaussian and phase via rational
arithmetic on their Gram, squared-distance and angle parameters. -/
def update (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) (ℓ : ℕ) : LatticeData (m + n) :=
  Exponentials.withApproximations (data b z L A c p H) (gram H.k H.l (basis A L p H))
    (fun q => energy H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H)
      (H.coeffEquiv q))
    (fun q => angle H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H)
      (H.coeffEquiv q)) ℓ

def expansion (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n)
    (H : ∀ p : Active b J L, Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p.val)) :=
  latticeExpansion (Box.products b J L).attach (fun p => Box.coeff b p.val)
    (fun p => update b z L A c p.val (H p) (bits b (m + n))) (radius b (m + n))

def output (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n)
    (H : ∀ p : Active b J L, Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p.val)) : ℂ :=
  (expansion b J z L A c H).output (bits b (m + n))

section Error

variable {L : Fin (m + n) → ℕ} {A : QCols m n}

/-- All three approximation errors now follow from the rational algorithms
and the exact descriptions of the parameters above. -/
theorem accuracy (hb : 4 ≤ b) (hD : m + n ≤ 2 * b)
    (hB : 1 ≤ B) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |(A i j : ℝ)| ≤ 1) (z : Fin (m + n) → ℤ) (c : QV n)
    {p : Box.ProductIndex (m + n) J} (hp : p ∈ Box.products b J L)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) (R : ℝ) :
    (update b z L A c p H (bits b (m + n))).Accuracy (bits b (m + n)) R := by
  unfold update
  refine Exponentials.withApproximations_accuracy (data b z L A c p H) (gram_pos A L p H)
    (recip_eq b z L A c p H) ?_ (fun q _ => gauss_eq b z L A c p H q)
    (phase_eq b z L A c p H) (det_width_le hb hL hvol hp) ?_
  · exact fun _q _ => RationalGeometry.energy_nonneg _ _ _ _ _ _
  · exact box_recip_le (A := A.map (Rat.cast : ℚ → ℝ)) hb hD hB hbudget hL hmax hp ha
      H.order H.M (realMatrix_det_ne_zero H.unimodular) H.orthogonal H.triangular

theorem estimates (hb : 4 ≤ b) (hmin : 2 ≤ m + n) (hD : m + n ≤ 2 * b)
    (hB : 1 ≤ B) (hBmax : B ≤ 2 ^ b) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |(A i j : ℝ)| ≤ 1) (z : Fin (m + n) → ℤ) (c : QV n)
    (H : ∀ p : Active b J L, Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p.val)) :
    (expansion b J z L A c H).Estimates (m + n) (bits b (m + n)) (radius b (m + n)) := by
  have hx (i) := (hmax i).trans hBmax
  unfold expansion
  refine lattice_estimates hmin hD (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))
    _ _ _ ?_ ?_ ?_
  · rw [card_attach]
    exact (Box.products_card_le hb J L hx).trans (expansion_bound _ _)
  · rw [sum_attach _ (fun p => ‖Box.coeff b p‖)]
    refine (Box.coeff_mass_le hb J L hx).trans ?_
    exact_mod_cast expansion_bound b (m + n)
  · exact fun p _ => accuracy hb hD hB hbudget hL hmax hvol ha z c p.property (H p) _

/-- The rational updates change only the approximate factors used in the
finite sum. The exact window is still the original sparse Gaussian expansion. -/
theorem window_eq (hL : ∀ i, 0 < L i) (z : Fin (m + n) → ℤ) (c : QV n)
    (H : ∀ p : Active b J L, Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p.val)) :
    (expansion b J z L A c H).window = ∑' x,
      WindowTheta.phase (A.map (Rat.cast : ℚ → ℝ)) (castVec c) x * Box.weight b J z L x :=
  theta_window z (castVec c) hL H (radius b (m + n)) id

/-- Error of the box sum with rationally evaluated elementary factors. -/
theorem error_lt (hb : 4 ≤ b) (hmin : 2 ≤ m + n) (hD : m + n ≤ 2 * b)
    (hJ : 0 < J) (hcut : 64 * b < 2 ^ J * Box.basePrecision b)
    (hB : 1 ≤ B) (hBmax : B ≤ 2 ^ b) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |(A i j : ℝ)| ≤ 1) (z : Fin (m + n) → ℤ) (c : QV n)
    (H : ∀ p : Active b J L, Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p.val)) :
    ‖output b J z L A c H - ∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)),
        WindowTheta.phase (A.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ)) x‖ <
      (1 / 2 : ℝ) ^ (20 * b) :=
  box_output_error_lt hb hD hJ hcut z L hL (fun i => (hmax i).trans hBmax) hvol
    (WindowTheta.phase (A.map (Rat.cast : ℚ → ℝ)) (castVec c))
    (fun x => (WindowTheta.phase_norm _ _ x).le) (Real.sq_sqrt (by positivity))
    (estimates hb hmin hD hB hBmax hbudget hL hmax hvol ha z c H)
    (window_eq hL z c H)

end Error

end

end DLog.RationalFrame
