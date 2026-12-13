import DLog.Expansion
import DLog.WindowTheta

/-!
# Exact rational input to the first Poisson transformation

All definitions below are executable. The rational mask uses the same rounded
integer numerators as the analytic specification. The geometry is evaluated by
diagonal scaling and products, without computing a general determinant.
-/

namespace DLog.RationalProducts

open Matrix Finset

variable {m n D J : ℕ}

/-! ## Rational widths, centers and block geometry -/

def width (L : Fin D → ℕ) (p : Box.ProductIndex D J) (i : Fin D) : ℚ :=
  (L i : ℚ) / 2 ^ (Box.point (p.2 i)).1

def center (b : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (p : Box.ProductIndex D J)
    (i : Fin D) : ℚ :=
  (z i : ℚ) - 1 / 2 + (Box.point (p.2 i)).2 *
    (width L p i / Boundary.rho (Box.effective b p i))

theorem cast_width (L : Fin D → ℕ) (p : Box.ProductIndex D J) :
    (fun i => (width L p i : ℝ)) = Box.width L p := by
  funext i
  simp only [width, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  rfl

theorem cast_center (b : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (p : Box.ProductIndex D J) :
    (fun i => (center b z L p i : ℝ)) = Box.center b z L p := by
  funext i
  rw [center, Rat.cast_add, Rat.cast_sub, Rat.cast_intCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast]
  have hw : (width L p i : ℝ) = Box.width L p i := congrFun (cast_width L p) i
  rw [hw]
  rfl

/-- The lower left block is computed by multiplying each row of the transpose
by the corresponding negative width. -/
def basis (A : Matrix (Fin m) (Fin n) ℚ) (W : Fin (m + n) → ℚ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ :=
  fromBlocks (diagonal fun i => (W (Fin.castAdd n i))⁻¹) 0
    (Matrix.of fun i j => -(W (Fin.natAdd m i) * A j i)) (diagonal (W ∘ Fin.natAdd m))

def shift (c : Fin n → ℚ) (W a : Fin (m + n) → ℚ) : Fin m ⊕ Fin n → ℚ :=
  Sum.elim (fun i => -((W (Fin.castAdd n i))⁻¹ * a (Fin.castAdd n i)))
    (fun i => -(W (Fin.natAdd m i) * c i))

def frequency (m n : ℕ) (W a : Fin (m + n) → ℚ) : Fin m ⊕ Fin n → ℚ :=
  Sum.elim (fun _ => 0) (fun i => -((W (Fin.natAdd m i))⁻¹ * a (Fin.natAdd m i)))

def det (m n : ℕ) (W : Fin (m + n) → ℚ) : ℚ := ∏ i : Fin n, W (Fin.natAdd m i)

theorem cast_basis (A : Matrix (Fin m) (Fin n) ℚ) (W : Fin (m + n) → ℚ) :
    (basis A W).map (Rat.cast : ℚ → ℝ) =
      WindowTheta.basis (A.map (Rat.cast : ℚ → ℝ)) (fun i => (W i : ℝ)) := by
  ext i j
  cases i <;> cases j <;>
    simp [basis, WindowTheta.basis, Poisson.blockBasis, diagonal_apply, diagonal_mul,
      apply_ite (Rat.cast : ℚ → ℝ)]

theorem cast_shift (c : Fin n → ℚ) (W a : Fin (m + n) → ℚ) :
    (fun i => (shift c W a i : ℝ)) =
      WindowTheta.shift (fun i => (c i : ℝ)) (fun i => (W i : ℝ)) (fun i => (a i : ℝ)) := by
  funext i
  cases i <;> simp [shift, WindowTheta.shift, Poisson.blockShift, mulVec_diagonal]

theorem cast_frequency (m n : ℕ) (W a : Fin (m + n) → ℚ) :
    (fun i => (frequency m n W a i : ℝ)) =
      WindowTheta.frequency m n (fun i => (W i : ℝ)) (fun i => (a i : ℝ)) := by
  funext i
  cases i <;> simp [frequency, WindowTheta.frequency, Poisson.blockFrequency, mulVec_diagonal]

theorem cast_det (m n : ℕ) (W : Fin (m + n) → ℚ) :
    (det m n W : ℝ) = WindowTheta.det m n (fun i => (W i : ℝ)) := by
  rw [det, Rat.cast_prod, WindowTheta.det, det_diagonal]
  rfl

theorem cast_basis_product (A : Matrix (Fin m) (Fin n) ℚ) (L : Fin (m + n) → ℕ)
    (p : Box.ProductIndex (m + n) J) :
    (basis A (width L p)).map (Rat.cast : ℚ → ℝ) =
      WindowTheta.basis (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p) := by
  rw [cast_basis, cast_width]

theorem cast_shift_product (c : Fin n → ℚ) (b : ℕ) (z : Fin (m + n) → ℤ)
    (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J) :
    (fun i => (shift c (width L p) (center b z L p) i : ℝ)) =
      WindowTheta.shift (fun i => (c i : ℝ)) (Box.width L p) (Box.center b z L p) := by
  rw [cast_shift, cast_width, cast_center]

theorem cast_frequency_product (m n b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (p : Box.ProductIndex (m + n) J) :
    (fun i => (frequency m n (width L p) (center b z L p) i : ℝ)) =
      WindowTheta.frequency m n (Box.width L p) (Box.center b z L p) := by
  rw [cast_frequency, cast_width, cast_center]

theorem cast_det_product (m n : ℕ) (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J) :
    (det m n (width L p) : ℝ) = WindowTheta.det m n (Box.width L p) := by
  rw [cast_det, cast_width]


/-! ## Executable finite index sets -/

/-- Half-open integer interval obtained by translating a natural range. -/
def intRange (a b : ℤ) : Finset ℤ :=
  (range (b - a).toNat).map ⟨fun j : ℕ => a + j, by
    intro j k h
    dsimp at h
    omega⟩

theorem intRange_eq (a b : ℤ) : intRange a b = Ico a b := by
  ext x
  simp only [intRange, mem_map, mem_range, mem_Ico]
  change (∃ j : ℕ, j < (b - a).toNat ∧ a + (j : ℤ) = x) ↔ a ≤ x ∧ x < b
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(x - a).toNat, by omega, by omega⟩

def offsets (K : ℕ) : Finset ℤ := intRange (-(K : ℤ)) (K + 1)

theorem offsets_eq (K : ℕ) : offsets K = Boundary.offsets K := by
  ext u
  rw [offsets, intRange_eq, Boundary.offsets, mem_Ico, mem_Icc]
  omega

/-- The two bands are merged before enumeration whenever they overlap. -/
def bands (N K : ℕ) : Finset ℤ :=
  if N ≤ 2 * K then intRange (-(K : ℤ)) ((N : ℤ) + K)
  else intRange (-(K : ℤ)) K ∪ intRange ((N : ℤ) - K) ((N : ℤ) + K)

theorem bands_eq (N K : ℕ) : bands N K = Boundary.bands N K := by
  rw [bands, Boundary.bands]
  split
  · ext k
    simp only [intRange_eq, mem_union, mem_Ico]
    omega
  · rw [intRange_eq, intRange_eq]

def indices (q : ℕ) : ℕ → Finset ℤ
  | 0 => intRange 0 (Boundary.rho q)
  | i + 1 => bands (Boundary.count (Boundary.rho q) (i + 1)) (Boundary.rho q ^ 2)

theorem indices_eq (q : ℕ) : indices q = Boundary.indices q := by
  funext i
  cases i with
  | zero => rw [indices, intRange_eq, Boundary.indices]
  | succ i => rw [indices, bands_eq, Boundary.indices]

def points (q L : ℕ) : Finset Box.Point :=
  (range (Boundary.levels q L + 1)).sigma (indices q)

def axis (b L j : ℕ) : Finset Box.Axis :=
  (points (Box.precision b j) L).disjSum
    (if j = 0 then ∅ else points (Box.precision b (j - 1)) L)

theorem points_eq (q L : ℕ) : points q L = Box.points q L := by
  rw [points, indices_eq, Box.points]

theorem axis_eq (b L j : ℕ) : axis b L j = Box.axis b L j := by
  rw [axis, points_eq, points_eq, Box.axis]

/-- Computable enumeration of the sparse products, using the same retained
precision vectors as the analytic expansion. -/
def products (b J : ℕ) (L : Fin D → ℕ) : Finset (Box.ProductIndex D J) :=
  (Box.retained D b J).sigma fun k => Fintype.piFinset fun i => axis b (L i) (k i)

theorem products_eq (b J : ℕ) (L : Fin D → ℕ) : products b J L = Box.products b J L := by
  simp only [products, axis_eq, Box.products]

/-! ## Exact signed product weights -/

def beta (N K : ℕ) (f : ℤ → ℚ) (k : ℤ) : ℚ :=
  ∑ u ∈ offsets K with u % 2 = k % 2 ∧ 0 ≤ k - u ∧ k - u < (N : ℤ), f u

theorem cast_beta (N K : ℕ) (f : ℤ → ℚ) (k : ℤ) :
    (beta N K f k : ℝ) = Boundary.beta N K (fun u => (f u : ℝ)) k := by
  rw [beta, offsets_eq, Rat.cast_sum, Boundary.beta]

def indicator (N : ℕ) (k : ℤ) : ℚ := if 0 ≤ k ∧ k < (N : ℤ) then 1 else 0

theorem cast_indicator (N : ℕ) (k : ℤ) : (indicator N k : ℝ) = Boundary.indicator N k := by
  simp only [indicator, Boundary.indicator, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_one, Rat.cast_zero]

/-- The coarse coefficient or a combined endpoint coefficient. The finite
mask is computed entirely with rational arithmetic. -/
def coefficient (q : ℕ) : ℕ → ℤ → ℚ
  | 0, _ => 1 / (Boundary.rho q : ℚ)
  | i + 1, k =>
    let A := Boundary.rho q
    let N := Boundary.count A (i + 1)
    (indicator N k - beta N (A ^ 2) (Gaussian.bRat q (A ^ 2)) k) / A

theorem cast_coefficient (q i : ℕ) (k : ℤ) :
    (coefficient q i k : ℝ) = Boundary.coefficient q i k := by
  cases i with
  | zero =>
    rw [coefficient, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Boundary.coefficient]
  | succ i =>
    simp only [coefficient, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, cast_indicator,
      cast_beta, Gaussian.bRat_eq q _ (Boundary.rho q), Boundary.coefficient, Boundary.weight]

def axisCoeff (b j : ℕ) : Box.Axis → ℚ
  | .inl v => coefficient (Box.precision b j) v.1 v.2
  | .inr v => -coefficient (Box.precision b (j - 1)) v.1 v.2

theorem cast_axisCoeff (b j : ℕ) (v : Box.Axis) :
    (axisCoeff b j v : ℝ) = Box.axisCoeff b j v := by
  cases v <;> simp only [axisCoeff, Box.axisCoeff, Rat.cast_neg, cast_coefficient]

def coeff (b : ℕ) (p : Box.ProductIndex D J) : ℚ :=
  ∏ i, axisCoeff b (p.1 i) (p.2 i)

theorem cast_coeff (b : ℕ) (p : Box.ProductIndex D J) : (coeff b p : ℂ) = Box.coeff b p := by
  rw [coeff, Rat.cast_prod, Box.coeff]
  apply prod_congr rfl
  intro i _
  rw [← Complex.ofReal_ratCast, cast_axisCoeff]

theorem cast_coeff_real (b : ℕ) (p : Box.ProductIndex D J) :
    (coeff b p : ℝ) = (Box.coeff b p).re := by
  rw [← cast_coeff, ← Complex.ofReal_ratCast, Complex.ofReal_re]


/-! ## Rational inputs to the transformed sum -/

/-- The signed scalar outside the first transformed theta sum. -/
def prefactor (m n b : ℕ) (L : Fin (m + n) → ℕ) (p : Box.ProductIndex (m + n) J) : ℚ :=
  coeff b p * det m n (width L p)

theorem cast_prefactor (m n b : ℕ) (L : Fin (m + n) → ℕ)
    (p : Box.ProductIndex (m + n) J) :
    (prefactor m n b L p : ℂ) =
      Box.coeff b p * (WindowTheta.det m n (Box.width L p) : ℂ) := by
  rw [prefactor, Rat.cast_mul, cast_coeff, ← Complex.ofReal_ratCast, cast_det_product]

theorem width_pos (L : Fin D → ℕ) (hL : ∀ i, 0 < L i) (p : Box.ProductIndex D J)
    (i : Fin D) : 0 < width L p i := by
  unfold width
  have := hL i
  positivity

theorem det_pos (m n : ℕ) {W : Fin (m + n) → ℚ} (hW : ∀ i, 0 < W i) :
    0 < det m n W :=
  prod_pos fun _ _ => hW _

theorem basis_det_pos (A : Matrix (Fin m) (Fin n) ℚ) {W : Fin (m + n) → ℚ}
    (hW : ∀ i, 0 < W i) : 0 < (basis A W).det := by
  rw [basis, det_fromBlocks_zero₁₂, det_diagonal, det_diagonal]
  exact mul_pos (prod_pos fun _ _ => inv_pos.mpr (hW _)) (prod_pos fun _ _ => hW _)

/-- Coordinates in any ordering supplied by the lattice reduction. -/
def orderedBasis (A : Matrix (Fin m) (Fin n) ℚ) (W : Fin (m + n) → ℚ)
    (r : Fin D ≃ Fin m ⊕ Fin n) : Matrix (Fin D) (Fin D) ℚ :=
  (basis A W).submatrix r r

theorem cast_orderedBasis (A : Matrix (Fin m) (Fin n) ℚ) (W : Fin (m + n) → ℚ)
    (r : Fin D ≃ Fin m ⊕ Fin n) :
    (orderedBasis A W r).map (Rat.cast : ℚ → ℝ) =
      (WindowTheta.basis (A.map (Rat.cast : ℚ → ℝ)) (fun i => (W i : ℝ))).submatrix r r := by
  rw [orderedBasis, ← submatrix_map, cast_basis]

theorem orderedBasis_det_pos (A : Matrix (Fin m) (Fin n) ℚ) {W : Fin (m + n) → ℚ}
    (hW : ∀ i, 0 < W i) (r : Fin D ≃ Fin m ⊕ Fin n) : 0 < (orderedBasis A W r).det := by
  rw [orderedBasis, det_submatrix_equiv_self]
  exact basis_det_pos A hW

/-- All arguments of the first transformed theta value are obtained by
embedding rational data, including after an arbitrary coordinate reordering. -/
theorem value_eq_ordered (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin n → ℚ)
    (W a : Fin (m + n) → ℚ) (hW : ∀ i, 0 < W i) (r : Fin D ≃ Fin m ⊕ Fin n) :
    WindowTheta.value (A.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ))
        (fun i => (W i : ℝ)) (fun i => (a i : ℝ)) =
      Poisson.theta ((orderedBasis A W r).map (Rat.cast : ℚ → ℝ))
        (fun i => (shift c W a (r i) : ℝ)) (fun i => (frequency m n W a (r i) : ℝ)) := by
  rw [WindowTheta.value_eq_theta _ _ _ _ (fun i => Rat.cast_pos.mpr (hW i)) r,
    cast_orderedBasis, ← cast_shift, ← cast_frequency]
  rfl

/-- Exact expansion of the entire weighted lattice sum using only the
computable product set, prefactors, bases, shifts and frequencies. -/
theorem window_eq_theta (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin n → ℚ) :
    (∑' x, WindowTheta.phase (A.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ)) x *
      Box.weight b J z L x) =
    ∑ p ∈ products b J L, (prefactor m n b L p : ℂ) *
      Poisson.theta ((basis A (width L p)).map (Rat.cast : ℚ → ℝ))
        (fun i => (shift c (width L p) (center b z L p) i : ℝ))
        (fun i => (frequency m n (width L p) (center b z L p) i : ℝ)) := by
  rw [WindowTheta.window_eq_theta b J z L hL, products_eq]
  refine sum_congr rfl fun p _ => ?_
  rw [cast_prefactor, cast_basis_product, cast_shift_product, cast_frequency_product, mul_assoc]
  rfl

end DLog.RationalProducts
