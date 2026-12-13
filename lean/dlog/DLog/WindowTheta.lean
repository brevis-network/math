import DLog.Expansion
import DLog.Poisson
import DLog.Triangular

/-!
# From a sparse Gaussian window to finitely many theta sums

The box coordinates are ordered as the concatenation of two integer vectors.
Each retained product has its own basis, translation, frequency and determinant.
The signed sparse coefficient stays outside both Poisson transformations.
-/

noncomputable section

namespace DLog.WindowTheta

open Matrix

variable {m n J : ℕ}

/-- The bilinear phase on a single vector of box coordinates. -/
def phase (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (x : Fin (m + n) → ℤ) : ℂ :=
  let u := fun i => (x (Fin.castAdd n i) : ℝ)
  let v := fun i => (x (Fin.natAdd m i) : ℝ)
  Poisson.e (u ⬝ᵥ A *ᵥ v + c ⬝ᵥ v)

@[simp] theorem phase_norm (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (x : Fin (m + n) → ℤ) : ‖phase A c x‖ = 1 := Poisson.norm_e _

theorem phase_append (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (x : Fin m → ℤ) (y : Fin n → ℤ) :
    phase A c (Fin.append x y) =
      Poisson.e ((fun i => (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i => (y i : ℝ)) +
        c ⬝ᵥ (fun i => (y i : ℝ))) := by
  simp only [phase, Fin.append_left, Fin.append_right]

/-- Determinant of the width matrix of the second block. -/
def det (m n : ℕ) (W : Fin (m + n) → ℝ) : ℝ := (diagonal (W ∘ Fin.natAdd m)).det

theorem det_pos {W : Fin (m + n) → ℝ} (hW : ∀ i, 0 < W i) : 0 < det m n W := by
  rw [det, det_diagonal]
  exact Finset.prod_pos fun i _ => hW _

def basis (A : Matrix (Fin m) (Fin n) ℝ) (W : Fin (m + n) → ℝ) :=
  Poisson.blockBasis (W ∘ Fin.castAdd n) (W ∘ Fin.natAdd m) A

def shift (c : Fin n → ℝ) (W a : Fin (m + n) → ℝ) :=
  Poisson.blockShift (W ∘ Fin.castAdd n) (W ∘ Fin.natAdd m) (a ∘ Fin.castAdd n) c

def frequency (m n : ℕ) (W a : Fin (m + n) → ℝ) :=
  Poisson.blockFrequency m (W ∘ Fin.natAdd m) (a ∘ Fin.natAdd m)

/-- One lattice theta sum. Its determinant factor and sparse coefficient are separate. -/
def value (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (W a : Fin (m + n) → ℝ) : ℂ :=
  Poisson.theta (basis A W) (shift c W a) (frequency m n W a)

theorem basis_det_pos (A : Matrix (Fin m) (Fin n) ℝ) {W : Fin (m + n) → ℝ}
    (hW : ∀ i, 0 < W i) : 0 < (basis A W).det :=
  Poisson.blockBasis_det_pos (fun i => hW (Fin.castAdd n i)) (fun i => hW (Fin.natAdd m i)) A

/-- Identity of individual summands, including the order of the two coordinate blocks. -/
theorem blockTerm_eq_initial (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (W a : Fin (m + n) → ℝ) (p : (Fin m → ℤ) × (Fin n → ℤ)) :
    Box.blockTerm W a (phase A c) p =
      Poisson.initial (W ∘ Fin.castAdd n) (W ∘ Fin.natAdd m)
        (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m) (Poisson.frequency A c) p := by
  obtain ⟨x, y⟩ := p
  rw [Poisson.initial_product, Complex.ofReal_mul, mul_comm]
  simp only [Box.blockTerm, Box.gaussian, phase_append]

/-- First transformation for arbitrary positive real widths and arbitrary centers.
Both the original block sum and the lattice sum converge absolutely. -/
theorem block_theta (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (W a : Fin (m + n) → ℝ) (hW : ∀ i, 0 < W i) :
    Summable (fun p => ‖Box.blockTerm W a (phase A c) p‖) ∧
    Summable (fun w : Set.range (Poisson.latticePoint (basis A W) (shift c W a)) =>
      ‖Poisson.thetaTerm (frequency m n W a) w.val‖) ∧
    (∑' p, Box.blockTerm W a (phase A c) p) = (det m n W : ℂ) * value A c W a := by
  simp_rw [blockTerm_eq_initial]
  exact Poisson.first_poisson_theta (S := W ∘ Fin.castAdd n) (T := W ∘ Fin.natAdd m)
    (fun i => hW _) (fun i => hW _) (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m) A c

/-- Per-product identity for the sparse expansion, with no cutoff hypothesis. -/
theorem joint_eq_theta (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (p : Box.ProductIndex (m + n) J) :
    Box.joint z L (phase A c) b p =
      (det m n (Box.width L p) : ℂ) * value A c (Box.width L p) (Box.center b z L p) := by
  rw [Box.joint_eq_blocks]
  exact (block_theta A c _ _ (Box.width_pos L hL p)).2.2

/-- The complete retained window is a finite signed sum of lattice theta sums. -/
theorem window_eq_theta (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    (∑' x, phase A c x * Box.weight b J z L x) =
      ∑ p ∈ Box.products b J L, Box.coeff b p * ((det m n (Box.width L p) : ℂ) *
        value A c (Box.width L p) (Box.center b z L p)) := by
  rw [Box.phase_weight_eq_blocks b J z L hL (phase A c) (fun x => (phase_norm A c x).le)]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (Box.coeff b p * ·) (block_theta A c _ _ (Box.width_pos L hL p)).2.2

section Reindex

open Triangular

variable {d : ℕ}

/-- The same shifted lattice has the same theta value in every basis. -/
theorem theta_eq_of_range {F G : Mat d} {δ : V d}
    (h : Set.range (Poisson.latticePoint F δ) = Set.range (Poisson.latticePoint G δ))
    (ξ : V d) : Poisson.theta F δ ξ = Poisson.theta G δ ξ := by
  unfold Poisson.theta
  rw [h]

/-- Present the block lattice in any equivalent order of coordinates. -/
theorem value_eq_theta (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (W a : Fin (m + n) → ℝ) (hW : ∀ i, 0 < W i) (r : Fin d ≃ Fin m ⊕ Fin n) :
    value A c W a = Poisson.theta ((basis A W).submatrix r r) (shift c W a ∘ r)
      (frequency m n W a ∘ r) := by
  have hf := (basis_det_pos A hW).ne'
  have hs := (block_theta A c W a hW).2.1
  let E := Equiv.ofInjective _ (Poisson.latticePoint_injective hf (shift c W a))
  exact (theta_equiv hf r (shift c W a) (frequency m n W a) (E.summable_iff.mpr hs)).symm

/-- Any basis of the same lattice may replace the reordered block basis. -/
theorem value_eq_reduced (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (W a : Fin (m + n) → ℝ) (hW : ∀ i, 0 < W i) (r : Fin d ≃ Fin m ⊕ Fin n) (F : Mat d)
    (hr : Set.range (Poisson.latticePoint F (shift c W a ∘ r)) =
      Set.range (Poisson.latticePoint ((basis A W).submatrix r r) (shift c W a ∘ r))) :
    value A c W a = Poisson.theta F (shift c W a ∘ r) (frequency m n W a ∘ r) :=
  (value_eq_theta A c W a hW r).trans (theta_eq_of_range hr.symm _)

/-- Equality of the underlying integer lattices is preserved by any common shift. -/
theorem shifted_range_eq {F G : Mat d}
    (h : Set.range (Poisson.latticePoint F 0) = Set.range (Poisson.latticePoint G 0))
    (δ : V d) :
    Set.range (Poisson.latticePoint F δ) = Set.range (Poisson.latticePoint G δ) := by
  have hs (H : Mat d) : Poisson.latticePoint H δ = (· + δ) ∘ Poisson.latticePoint H 0 := by
    funext z
    simp [Poisson.latticePoint]
  rw [hs, hs G, Set.range_comp, Set.range_comp, h]

/-- Inclusion of integer lattices gives a factorization by a matrix with
integer entries. In particular, any basis generating a full lattice has full rank. -/
theorem det_ne_zero_of_range {F G : Mat d} (hg : G.det ≠ 0)
    (h : Set.range (Poisson.latticePoint G 0) ⊆ Set.range (Poisson.latticePoint F 0)) :
    F.det ≠ 0 := by
  have hex (j : Fin d) : ∃ z : Fin d → ℤ, F *ᵥ (fun i => (z i : ℝ)) = G.col j := by
    let v : Fin d → ℤ := Pi.single j 1
    obtain ⟨z, hz⟩ := h (Set.mem_range_self v)
    have he : (fun i => (v i : ℝ)) = Pi.single j 1 := by
      funext i
      simp [v, Pi.single_apply]
    simp only [Poisson.latticePoint, add_zero, he, mulVec_single_one] at hz
    exact ⟨z, hz⟩
  choose z hz using hex
  let B : Mat d := Matrix.of fun i j => (z j i : ℝ)
  have he : F * B = G := by
    ext i j
    exact congrFun (hz j) i
  rw [← he, det_mul] at hg
  exact (mul_ne_zero_iff.mp hg).1

end Reindex

section Second

open Triangular

/-- An ordered basis of the same lattice and the position of its split.
Either side can be empty. -/
structure Cut (A : Matrix (Fin m) (Fin n) ℝ) (W : Fin (m + n) → ℝ) where
  k : ℕ
  l : ℕ
  order : Fin (k + l) ≃ Fin m ⊕ Fin n
  F : Mat (k + l)
  nonsingular : F.det ≠ 0
  same : Set.range (Poisson.latticePoint F 0) =
    Set.range (Poisson.latticePoint ((basis A W).submatrix order order) 0)

namespace Cut

variable {A : Matrix (Fin m) (Fin n) ℝ} {W : Fin (m + n) → ℝ}

/-- A replacement basis needs just the equality of integer lattices. -/
def ofRange (hW : ∀ i, 0 < W i) (k l : ℕ) (r : Fin (k + l) ≃ Fin m ⊕ Fin n)
    (F : Mat (k + l)) (hr : Set.range (Poisson.latticePoint F 0) =
      Set.range (Poisson.latticePoint ((basis A W).submatrix r r) 0)) : Cut A W where
  k := k
  l := l
  order := r
  F := F
  nonsingular := det_ne_zero_of_range
    (by rw [det_submatrix_equiv_self]; exact (basis_det_pos A hW).ne') hr.ge
  same := hr

/-- Every position of the original basis gives a cut, without any reduction. -/
def original (A : Matrix (Fin m) (Fin n) ℝ) (W : Fin (m + n) → ℝ) (hW : ∀ i, 0 < W i)
    (k l : ℕ) (hd : k + l = m + n) : Cut A W :=
  let r := (finCongr hd).trans (finSumFinEquiv (m := m) (n := n)).symm
  ofRange hW k l r ((basis A W).submatrix r r) rfl

variable (C : Cut A W)

/-- One orthogonal frame, independent of the translation and modulation. -/
def U : Mat (C.k + C.l) := (partial_ordered_sets C.k C.l C.nonsingular).choose

theorem orthogonal : C.Uᵀ * C.U = 1 :=
  (partial_ordered_sets C.k C.l C.nonsingular).choose_spec.1

theorem positive : Positive (C.U * C.F) :=
  (partial_ordered_sets C.k C.l C.nonsingular).choose_spec.2.1

/-- Prefix covolume in the original coordinates. -/
def volume : ℝ := Real.sqrt (prefixGram C.k C.l C.F).det

theorem volume_pos : 0 < C.volume := by
  rw [volume, ← front_covolume C.orthogonal C.positive]
  exact C.positive.front_pos.det_pos

/-- The suffix representatives in the orthogonal frame. -/
def representatives (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) : Set (V C.k × V C.l) :=
  let R := C.U * C.F
  let δ := C.U *ᵥ (shift c W a ∘ C.order)
  Set.range (representative (back C.k C.l R) (cross C.k C.l R)
    (first C.k C.l δ) (last C.k C.l δ))

/-- The genuine integral-pairing dual of the prefix lattice. -/
def duals : Set (V C.k) := dualSet (front C.k C.l (C.U * C.F))

/-- One transformed point consists of a representative and a dual vector. -/
abbrev Pair (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) :=
  ↥(C.representatives c a) × ↥C.duals

/-- Both parts of the transformed phase, including the prefix translation. -/
def summand (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) (p : C.Pair c a) : ℂ :=
  let ξ := C.U *ᵥ (frequency m n W a ∘ C.order)
  cosetTerm (first C.k C.l ξ) (last C.k C.l ξ) p.1.val p.2.val

/-- Second transformation in the chosen ordered basis and at the chosen cut. -/
theorem partial_eq (hW : ∀ i, 0 < W i) (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) :
    Summable (fun p => ‖C.summand c a p‖) ∧
    value A c W a = (C.volume : ℂ)⁻¹ *
      ∑' t : C.representatives c a, ∑' u : C.duals, C.summand c a (t, u) := by
  have hs := (partial_ordered_sets C.k C.l C.nonsingular).choose_spec.2.2
    (shift c W a ∘ C.order) (frequency m n W a ∘ C.order)
  have he := value_eq_reduced A c W a hW C.order C.F (shifted_range_eq C.same _)
  exact ⟨hs.2.1, he.trans hs.2.2⟩

/-- A single joint sum, useful for enumeration of the orthogonal direct sum. -/
def full (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) : ℂ := ∑' p, C.summand c a p

theorem value_eq_full (hW : ∀ i, 0 < W i) (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) :
    value A c W a = (C.volume : ℂ)⁻¹ * C.full c a := by
  obtain ⟨hs, he⟩ := C.partial_eq hW c a
  rw [full, hs.of_norm.tsum_prod]
  exact he

/-- A bijection from the suffix and prefix integer coordinates to the
representative and the actual dual vector in the transformed sum. -/
def coordinates (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) : Z C.l × Z C.k ≃ C.Pair c a :=
  let δ := C.U *ᵥ (shift c W a ∘ C.order)
  let E := Equiv.ofInjective _ (representative_injective C.positive.back_pos.det_pos.ne'
    (cross C.k C.l (C.U * C.F)) (first C.k C.l δ) (last C.k C.l δ))
  let D := Equiv.ofInjective _ (dual_injective C.positive.front_pos.det_pos.ne')
  E.prodCongr (D.trans (Equiv.setCongr (dual_range C.positive.front_pos.det_pos.ne')))

theorem summand_coordinates (c : Fin n → ℝ) (a : Fin (m + n) → ℝ)
    (p : Z C.l × Z C.k) :
    C.summand c a (C.coordinates c a p) =
      orderedTerm C.k C.l (C.U * C.F) (C.U *ᵥ (shift c W a ∘ C.order))
        (C.U *ᵥ (frequency m n W a ∘ C.order)) p := rfl

theorem full_eq_ordered (c : Fin n → ℝ) (a : Fin (m + n) → ℝ) :
    C.full c a = ∑' p, orderedTerm C.k C.l (C.U * C.F)
      (C.U *ᵥ (shift c W a ∘ C.order)) (C.U *ᵥ (frequency m n W a ∘ C.order)) p := by
  rw [full, ← (C.coordinates c a).tsum_eq, tsum_congr (C.summand_coordinates c a)]

end Cut

/-- The exact scalar supplied by one Gaussian product after both transformations. -/
theorem joint_eq_partial (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (p : Box.ProductIndex (m + n) J) (C : Cut A (Box.width L p)) :
    Box.joint z L (phase A c) b p = (det m n (Box.width L p) : ℂ) *
      (C.volume : ℂ)⁻¹ * C.full c (Box.center b z L p) := by
  rw [joint_eq_theta b z L hL A c p, C.value_eq_full (Box.width_pos L hL p), mul_assoc]

/-- Each Gaussian may use a different same-lattice basis and split point.
All the infinite sums on both sides are absolutely convergent. -/
theorem window_eq_partial (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (C : ∀ p : Box.ProductIndex (m + n) J, Cut A (Box.width L p)) :
    Summable (fun x => ‖phase A c x * Box.weight b J z L x‖) ∧
    (∀ p ∈ Box.products b J L,
      Summable (fun q => ‖(C p).summand c (Box.center b z L p) q‖)) ∧
    (∑' x, phase A c x * Box.weight b J z L x) =
      ∑ p ∈ Box.products b J L, Box.coeff b p *
        ((det m n (Box.width L p) : ℂ) * ((C p).volume : ℂ)⁻¹ *
          (C p).full c (Box.center b z L p)) := by
  have hp (x : Fin (m + n) → ℤ) := (phase_norm A c x).le
  refine ⟨Box.phase_weight_summable b J z L hL (phase A c) hp,
    fun p _ => ((C p).partial_eq (Box.width_pos L hL p) c (Box.center b z L p)).1, ?_⟩
  rw [Box.phase_weight_eq b J z L hL (phase A c) hp]
  exact Finset.sum_congr rfl fun p _ =>
    congrArg (Box.coeff b p * ·) (joint_eq_partial b z L hL A c p (C p))

end Second

end DLog.WindowTheta
