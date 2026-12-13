import DLog.Triangular
import DLog.Enumeration

/-!
# Reversed duals, projected blocks and enumeration

All bases have columns in Euclidean coordinates. Rectangular bases are
allowed, so the dual of a prefix is taken within its own real span.
-/

noncomputable section

namespace DLog.SplitGeometry

open Matrix DLog.Triangular

abbrev Cols (d n : ℕ) := Matrix (Fin d) (Fin n) ℝ

variable {d n m k : ℕ}

/-- Full column rank, expressed by the invertibility of the Gram matrix. -/
def Full (A : Cols d n) : Prop := (Aᵀ * A).det ≠ 0

/-- The dual basis inside the column span. -/
def dualBasis (A : Cols d n) : Cols d n := A * (Aᵀ * A)⁻¹

/-- Reversing columns is right multiplication by the reversal matrix. -/
def flipCols (A : Cols d n) : Cols d n := A.submatrix id Fin.rev

def revDual (A : Cols d n) : Cols d n := flipCols (dualBasis A)

def J (n : ℕ) : Mat n := flipCols 1

/-- The triangular factor in the reversed orthonormal frame. -/
def dualR (R : Mat n) : Mat n := ((Rᵀ)⁻¹).submatrix Fin.rev Fin.rev

/-- The lengths read from a triangular factor with positive diagonal. -/
def lengths (R : Mat n) : List ℝ := List.ofFn (fun i => R i i)

theorem flipCols_eq (A : Cols d n) : flipCols A = A * J n := by
  exact (mul_submatrix_one (Equiv.refl _) Fin.rev A).symm

@[simp] theorem flipCols_flipCols (A : Cols d n) : flipCols (flipCols A) = A := by
  ext i j
  simp [flipCols]

theorem Full.pair {A : Cols d n} (ha : Full A) : Aᵀ * dualBasis A = 1 := by
  rw [dualBasis, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]

theorem Full.pair' {A : Cols d n} (ha : Full A) : (dualBasis A)ᵀ * A = 1 := by
  simpa using congrArg Matrix.transpose ha.pair

theorem Full.reversed_pair {A : Cols d n} (ha : Full A) : Aᵀ * revDual A = J n := by
  rw [revDual, flipCols_eq, ← Matrix.mul_assoc, ha.pair, Matrix.one_mul]

theorem full_of_leftInverse {A B : Cols d n} (h : Bᵀ * A = 1) : Full A := by
  intro hz
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he := Matrix.conjTranspose_mul_self_mulVec_eq_zero A v
  rw [conjTranspose_eq_transpose_of_trivial] at he
  have h' := congrArg (Bᵀ *ᵥ ·) (he.mp hzero)
  rw [mulVec_mulVec, h, one_mulVec, mulVec_zero] at h'
  exact hv h'

theorem Full.dual {A : Cols d n} (h : Full A) : Full (dualBasis A) :=
  full_of_leftInverse h.pair

theorem Full.dual_dual {A : Cols d n} (h : Full A) : dualBasis (dualBasis A) = A := by
  have hp : (dualBasis A)ᵀ * dualBasis A * (Aᵀ * A) = 1 := by
    rw [Matrix.mul_assoc, show dualBasis A * (Aᵀ * A) = A by
      rw [dualBasis, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
        Matrix.mul_one], h.pair']
  rw [dualBasis, inv_eq_right_inv hp, dualBasis, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_one]

theorem dualBasis_mul (A : Cols d n) {U : Mat n}
    (hu : U.det ≠ 0) : dualBasis (A * U) = dualBasis A * (Uᵀ)⁻¹ := by
  rw [dualBasis, transpose_mul, Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (A * U), Matrix.mul_assoc A U,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), Matrix.mul_one, dualBasis]

/-- Updating a dual basis by `U` updates the original basis by
`U⁻ᵀ J` after returning to the reversed dual. -/
theorem dual_step {C : Cols d n} (hc : Full C) {U : Mat n} (hu : U.det ≠ 0) :
    revDual (dualBasis C * U) = C * ((Uᵀ)⁻¹ * J n) := by
  rw [revDual, dualBasis_mul _ hu, hc.dual_dual, flipCols_eq, Matrix.mul_assoc]

theorem inv_upper {R : Mat n} (hr : Positive R) : R⁻¹.IsUpperTriangular := by
  let := Matrix.invertibleOfIsUnitDet R (isUnit_iff_ne_zero.mpr hr.det_pos.ne')
  exact Matrix.blockTriangular_inv_of_blockTriangular hr.upper

theorem inv_diag {R : Mat n} (hr : Positive R) (i : Fin n) : R⁻¹ i i = (R i i)⁻¹ := by
  have h := congrArg (fun A : Mat n => A i i)
    (mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hr.det_pos.ne'))
  change (R * R⁻¹) i i = (1 : Mat n) i i at h
  rw [mul_apply, one_apply_eq, Finset.sum_eq_single i] at h
  · exact eq_inv_of_mul_eq_one_right h
  · intro j _ hji
    rcases hji.lt_or_gt with hlt | hgt
    · have hz : R i j = 0 := hr.upper hlt
      rw [hz, zero_mul]
    · have hz : R⁻¹ j i = 0 := inv_upper hr hgt
      rw [hz, mul_zero]
  · simp

theorem dualR_diag {R : Mat n} (hr : Positive R) (i : Fin n) :
    dualR R i i = (R i.rev i.rev)⁻¹ := by
  rw [dualR, ← transpose_nonsing_inv, submatrix_apply, transpose_apply, inv_diag hr]

theorem dualR_positive {R : Mat n} (hr : Positive R) : Positive (dualR R) := by
  refine ⟨?_, fun i => (dualR_diag hr i).symm ▸ inv_pos.mpr (hr.diag i.rev)⟩
  intro i j hij
  rw [dualR, ← transpose_nonsing_inv, submatrix_apply, transpose_apply]
  exact inv_upper hr (Fin.rev_lt_rev.mpr hij)

theorem dualR_lengths {R : Mat n} (hr : Positive R) :
    lengths (dualR R) = Enumeration.dual (lengths R) := by
  apply List.ext_getElem
  · simp [lengths, Enumeration.dual]
  · intro i hi hi'
    simp only [lengths, Enumeration.dual, List.getElem_ofFn, List.getElem_map,
      List.getElem_reverse, List.length_ofFn]
    rw [dualR_diag hr]
    simp [Fin.rev, Nat.sub_sub, add_comm]

theorem orthogonal_flip {X : Cols d n} (hx : Xᵀ * X = 1) :
    (flipCols X)ᵀ * flipCols X = 1 := by
  unfold flipCols
  rw [transpose_submatrix]
  change (Xᵀ.submatrix Fin.rev (Equiv.refl _)) *
    (X.submatrix (Equiv.refl _) Fin.rev) = _
  rw [submatrix_mul_equiv, hx, submatrix_one Fin.rev (Fin.revPerm.injective)]

theorem dualR_factor (X : Cols d n) (R : Mat n) :
    flipCols X * dualR R = flipCols (X * (Rᵀ)⁻¹) := by
  exact submatrix_mul_equiv X (Rᵀ)⁻¹ id Fin.revPerm Fin.rev

/-- Thin QR for the reversed dual, including its orthonormal frame,
positive triangular factor and the reversed reciprocal diagonal. -/
theorem reversed_qr {X : Cols d n} {R : Mat n} (hx : Xᵀ * X = 1) (hr : Positive R) :
    revDual (X * R) = flipCols X * dualR R ∧
    (flipCols X)ᵀ * flipCols X = 1 ∧ Positive (dualR R) ∧
    lengths (dualR R) = Enumeration.dual (lengths R) := by
  refine ⟨?_, orthogonal_flip hx, dualR_positive hr, dualR_lengths hr⟩
  rw [revDual, dualBasis_mul _ hr.det_pos.ne', dualR_factor, dualBasis,
    hx]
  simp

section Energy

open DLog.Enumeration (Coeff energy)
open Real

/-- A bijection of the full coefficient space preserving the squared
length. The node center may depend on the whole assigned suffix. -/
def Realizes {α : Type} (s : List ℝ) (f : α → ℝ) : Prop :=
  ∃ (center : List ℤ → ℝ) (e : Coeff s ≃ α), ∀ p, energy center s [] p = f (e p)

def branch (a : ℝ) (b : ℤ → List ℤ → ℝ) (z : List ℤ) : ℝ :=
  match z.reverse with
  | [] => a
  | i :: t => b i t.reverse

private theorem energy_branch (a : ℝ) (b : ℤ → List ℤ → ℝ) (i : ℤ) (s : List ℝ)
    (z : List ℤ) (p : Coeff s) :
    energy (branch a b) s (z ++ [i]) p = energy (b i) s z p := by
  induction s generalizing z with
  | nil => rfl
  | cons h s ih =>
    obtain ⟨j, q⟩ := p
    have he : branch a b (z ++ [i]) = b i z := by simp [branch]
    rw [energy, he, energy]
    exact congrArg (_ + ·) (ih (j :: z) q)

variable {α β : Type} {s : List ℝ} {f : α → ℝ}

theorem Realizes.transport {g : β → ℝ} (h : Realizes s f)
    (E : α ≃ β) (he : ∀ x, f x = g (E x)) : Realizes s g := by
  obtain ⟨c, e, hc⟩ := h
  exact ⟨c, e.trans E, fun p => (hc p).trans (he _)⟩

def cut (R : Mat (n + 1)) : Mat n := R.submatrix Fin.castSucc Fin.castSucc

theorem cut_positive {R : Mat (n + 1)} (hr : Positive R) : Positive (cut R) :=
  ⟨fun {_ _} hij => hr.upper (Fin.castSucc_lt_castSucc_iff.mpr hij), fun i => hr.diag i.castSucc⟩

def shifted (R : Mat (n + 1)) (c : V (n + 1)) (i : ℤ) : V n :=
  fun j => R j.castSucc (Fin.last n) * i + c j.castSucc

private def snoc (n : ℕ) : ℤ × Z n ≃ Z (n + 1) := Fin.snocEquiv (fun _ => ℤ)

def squared (x : V n) : ℝ := x ⬝ᵥ x

private theorem snoc_sq {R : Mat (n + 1)} (hr : Positive R) (c : V (n + 1))
    (i : ℤ) (z : Z n) :
    squared (point R (snoc n (i, z)) + c) =
      (R (Fin.last n) (Fin.last n) *
        ((i : ℝ) - (-c (Fin.last n) / R (Fin.last n) (Fin.last n)))) ^ 2 +
      squared (point (cut R) z + shifted R c i) := by
  have head (j : Fin n) : (point R (snoc n (i, z)) + c) j.castSucc =
      (point (cut R) z + shifted R c i) j := by
    simp [point, mulVec, dotProduct, Fin.sum_univ_castSucc, snoc, cut, shifted, add_assoc]
  have last : (point R (snoc n (i, z)) + c) (Fin.last n) =
      R (Fin.last n) (Fin.last n) *
        ((i : ℝ) - (-c (Fin.last n) / R (Fin.last n) (Fin.last n))) := by
    have hz (j : Fin n) : R (Fin.last n) j.castSucc = 0 := hr.upper (Fin.castSucc_lt_last j)
    simp [point, mulVec, dotProduct, Fin.sum_univ_castSucc, snoc, hz, mul_sub,
      mul_div_cancel₀ _ (hr.diag (Fin.last n)).ne']
  rw [squared, dotProduct, Fin.sum_univ_castSucc, last, add_comm, sq]
  simp_rw [head]
  rfl

/-- Transport along an equality of length lists. Only the indexing type
changes. There is no coefficient permutation at this step. -/
def castCoeff {s t : List ℝ} (h : s = t) : Coeff s ≃ Coeff t :=
  Equiv.cast (congrArg Coeff h)

theorem energy_cast {s t : List ℝ} (h : s = t) (c : List ℤ → ℝ) (z : List ℤ)
    (p : Coeff s) : energy c s z p = energy c t z (castCoeff h p) := by
  subst t
  rfl

private theorem lengths_zero (R : Mat 0) (s : List ℝ) : (lengths R).reverse ++ s = s := by
  simp [lengths]

private theorem lengths_step (R : Mat (n + 1)) (s : List ℝ) :
    (lengths R).reverse ++ s =
      R (Fin.last n) (Fin.last n) :: ((lengths (cut R)).reverse ++ s) := by
  rw [lengths, List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.cons_append]
  rfl

/-- Ordered centers from back substitution. At the first node use the
negative last shift divided by the last diagonal entry. Assigning the
integer `i` adds `i` times the last column to the remaining shifts. The
second block is reached after the first block has been exhausted. -/
def triangularCenter : {n : ℕ} → Mat n → V n → (List ℤ → ℝ) → List ℤ → ℝ
  | 0, _, _, tail => tail
  | n + 1, R, c, tail =>
    branch (-c (Fin.last n) / R (Fin.last n) (Fin.last n))
      (fun i => triangularCenter (cut R) (shifted R c i) tail)

/-- The head coefficient is the last integer coordinate. This map reads
only the dimensions and length lists. It is independent of the center,
the phase and the summand. -/
def triangularEquiv : {n : ℕ} → (R : Mat n) → (s : List ℝ) →
    Coeff ((lengths R).reverse ++ s) ≃ Z n × Coeff s
  | 0, R, s => (castCoeff (lengths_zero R s)).trans (Equiv.uniqueProd (Coeff s) (Z 0)).symm
  | n + 1, R, s =>
    (castCoeff (lengths_step R s)).trans
      (((Equiv.refl ℤ).prodCongr (triangularEquiv (cut R) s)).trans
        ((Equiv.prodAssoc ℤ (Z n) (Coeff s)).symm.trans
          ((snoc n).prodCongr (Equiv.refl (Coeff s)))))

private theorem triangularEquiv_step (R : Mat (n + 1)) (s : List ℝ)
    (p : Coeff ((lengths R).reverse ++ s)) :
    triangularEquiv R s p =
      let q := castCoeff (lengths_step R s) p
      let z := triangularEquiv (cut R) s q.2
      (snoc n (q.1, z.1), z.2) := by
  rw [triangularEquiv]
  rfl

/-- Pointwise energy identity. The tail is an arbitrary second block. -/
theorem triangularEnergy_eq {R : Mat n} (hr : Positive R) (c : V n)
    (tail : List ℤ → ℝ) (s : List ℝ) (p : Coeff ((lengths R).reverse ++ s)) :
    energy (triangularCenter R c tail) ((lengths R).reverse ++ s) [] p =
      squared (point R (triangularEquiv R s p).1 + c) +
        energy tail s [] (triangularEquiv R s p).2 := by
  induction n with
  | zero =>
    rw [energy_cast (lengths_zero R s)]
    simp only [triangularCenter, triangularEquiv, squared, dotProduct, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add]
    rfl
  | succ n ih =>
    rw [energy_cast (lengths_step R s)]
    rw [triangularEquiv_step, triangularCenter]
    generalize castCoeff (lengths_step R s) p = q
    obtain ⟨i, q⟩ := q
    let h := R (Fin.last n) (Fin.last n)
    let a := -c (Fin.last n) / h
    let b := fun j => triangularCenter (cut R) (shifted R c j) tail
    change (h * ((i : ℝ) - a))^2 + energy (branch a b) _ ([] ++ [i]) q =
      squared (point R (snoc n (i, (triangularEquiv (cut R) s q).1)) + c) +
        energy tail s [] (triangularEquiv (cut R) s q).2
    rw [energy_branch, snoc_sq hr, add_assoc]
    exact congrArg (_ + ·) (ih (cut_positive hr) (shifted R c i) q)

/-- Enumerate an upper triangular block, followed by a separately
realized block. The coordinates are visited from the last to the first. -/
theorem triangular_energy_add {R : Mat n} (hr : Positive R) (c : V n)
    (hf : Realizes s f) : Realizes ((lengths R).reverse ++ s)
      (fun p : Z n × α => squared (point R p.1 + c) + f p.2) := by
  obtain ⟨tail, e, he⟩ := hf
  refine ⟨triangularCenter R c tail,
    (triangularEquiv R s).trans ((Equiv.refl (Z n)).prodCongr e), fun p => ?_⟩
  rw [triangularEnergy_eq hr, he]
  rfl

/-- The coefficient map for a single block, with no trailing coordinates. -/
def blockEquiv (R : Mat n) : Coeff (lengths R).reverse ≃ Z n :=
  (castCoeff (List.append_nil (lengths R).reverse).symm).trans
    ((triangularEquiv R []).trans (Equiv.prodUnique (Z n) Unit))

theorem blockEnergy_eq {R : Mat n} (hr : Positive R) (c : V n)
    (p : Coeff (lengths R).reverse) :
    energy (triangularCenter R c (fun _ => 0)) (lengths R).reverse [] p =
      squared (point R (blockEquiv R p) + c) := by
  rw [energy_cast (List.append_nil (lengths R).reverse).symm, triangularEnergy_eq hr,
    energy, add_zero]
  rfl

theorem triangular_energy {R : Mat n} (hr : Positive R) (c : V n) :
    Realizes (lengths R).reverse (fun z => squared (point R z + c)) :=
  ⟨triangularCenter R c (fun _ => 0), blockEquiv R, blockEnergy_eq hr c⟩

private def revIndex (n : ℕ) : Z n ≃ Z n := Equiv.arrowCongr Fin.revPerm (Equiv.refl ℤ)

private theorem dual_point_sq (A : Mat n) (ξ : V n) (w : Z n) :
    squared (point (dualR A) w + (-ξ) ∘ Fin.rev) =
      squared (dual A (revIndex n w) - ξ) := by
  have he : point (dualR A) w + (-ξ) ∘ Fin.rev =
      (dual A (revIndex n w) - ξ) ∘ Fin.rev := by
    change (((Aᵀ)⁻¹).submatrix Fin.rev Fin.revPerm *ᵥ (fun i => (w i : ℝ))) + _ = _
    rw [submatrix_mulVec_equiv, sub_eq_add_neg]
    rfl
  rw [he]
  exact Equiv.sum_comp Fin.revPerm
    (fun i => (dual A (revIndex n w) - ξ) i * (dual A (revIndex n w) - ξ) i)

/-- Gaussian energy on the two orthogonal summands after partial Poisson
summation. The dual component uses the original, unreversed index. -/
def splitSq (A : Mat n) (B : Mat m) (b : V m) (ξ : V n) (p : Z m × Z n) : ℝ :=
  squared (point B p.1 + b) + squared (dual A p.2 - ξ)

private theorem split_order {A : Mat n} (ha : Positive A) (B : Mat m) :
    (lengths B ++ Enumeration.dual (lengths A)).reverse =
      (lengths (dualR A)).reverse ++ (lengths B).reverse := by
  rw [dualR_lengths ha, List.reverse_append]

/-- First visit the reversed dual block, then the projected suffix.
Only the two geometric shifts occur in the back substitution. -/
def splitCenter (A : Mat n) (B : Mat m) (b : V m) (ξ : V n) : List ℤ → ℝ :=
  triangularCenter (dualR A) ((-ξ) ∘ Fin.rev) (triangularCenter B b (fun _ => 0))

/-- Reindex to the original suffix and unreversed prefix dual indices. -/
def splitEquiv {A : Mat n} (ha : Positive A) (B : Mat m) :
    Coeff (lengths B ++ Enumeration.dual (lengths A)).reverse ≃ Z m × Z n :=
  (castCoeff (split_order ha B)).trans
    ((triangularEquiv (dualR A) (lengths B).reverse).trans
      (((revIndex n).prodCongr (blockEquiv B)).trans (Equiv.prodComm _ _)))

theorem splitEnergy_eq {A : Mat n} {B : Mat m} (ha : Positive A) (hb : Positive B)
    (b : V m) (ξ : V n) (p : Coeff (lengths B ++ Enumeration.dual (lengths A)).reverse) :
    energy (splitCenter A B b ξ) (lengths B ++ Enumeration.dual (lengths A)).reverse [] p =
      splitSq A B b ξ (splitEquiv ha B p) := by
  rw [splitCenter, energy_cast (split_order ha B), triangularEnergy_eq (dualR_positive ha),
    blockEnergy_eq hb, dual_point_sq, add_comm]
  rfl

/-- Translate enumeration coefficients bijectively to the integer indices
of the partial Poisson formula, with exactly the same squared length. -/
theorem split_energy {A : Mat n} {B : Mat m} (ha : Positive A) (hb : Positive B)
    (b : V m) (ξ : V n) :
    Realizes (lengths B ++ Enumeration.dual (lengths A)).reverse (splitSq A B b ξ) :=
  ⟨splitCenter A B b ξ, splitEquiv ha B, splitEnergy_eq ha hb b ξ⟩

/-- Exact complex phase, including the interaction between the prefix
dual point and the prefix component of the suffix representative. -/
def splitPhase (n m : ℕ) (R : Mat (n + m)) (c ξ : V (n + m)) (p : Z m × Z n) : ℂ :=
  Poisson.e (last n m ξ ⬝ᵥ (point (back n m R) p.1 + last n m c) +
    dual (front n m R) p.2 ⬝ᵥ projectedShift (cross n m R) (first n m c) p.1)

/-- Enumeration order for the geometric split in the rotated frame. -/
def order (n m : ℕ) (R : Mat (n + m)) : List ℝ :=
  (lengths (back n m R) ++ Enumeration.dual (lengths (front n m R))).reverse

/-- Back-substitution centers for this geometric frame. No value of the
theta sum is used to define the centers. -/
def thetaCenter (n m : ℕ) {F U : Mat (n + m)} (_hr : Positive (U * F))
    (c ξ : V (n + m)) : List ℤ → ℝ :=
  splitCenter (front n m (U * F)) (back n m (U * F))
    (last n m (U *ᵥ c)) (first n m (U *ᵥ ξ))

/-- Integer reindexing for this frame, independent of the shifts. -/
def thetaEquiv (n m : ℕ) {F U : Mat (n + m)} (hr : Positive (U * F)) :
    Coeff (order n m (U * F)) ≃ Z m × Z n :=
  splitEquiv hr.front_pos (back n m (U * F))

/-- The actual phase of the geometrically reindexed lattice point. -/
def thetaPhase (n m : ℕ) {F U : Mat (n + m)} (hr : Positive (U * F))
    (c ξ : V (n + m)) (p : Coeff (order n m (U * F))) : ℂ :=
  splitPhase n m (U * F) (U *ᵥ c) (U *ᵥ ξ) (thetaEquiv n m hr p)

theorem thetaPhase_norm (n m : ℕ) {F U : Mat (n + m)} (hr : Positive (U * F))
    (c ξ : V (n + m)) (p : Coeff (order n m (U * F))) :
    ‖thetaPhase n m hr c ξ p‖ = 1 := Poisson.norm_e _

theorem thetaEnergy_eq (n m : ℕ) {F U : Mat (n + m)} (hr : Positive (U * F))
    (c ξ : V (n + m)) (p : Coeff (order n m (U * F))) :
    energy (thetaCenter n m hr c ξ) (order n m (U * F)) [] p =
      splitSq (front n m (U * F)) (back n m (U * F))
        (last n m (U *ᵥ c)) (first n m (U *ᵥ ξ)) (thetaEquiv n m hr p) :=
  splitEnergy_eq hr.front_pos hr.back_pos _ _ _

/-- Each complex summand, before summing, agrees with the partial
Poisson term at its explicit integer indices. -/
theorem thetaTerm_eq (n m : ℕ) {F U : Mat (n + m)} (hr : Positive (U * F))
    (c ξ : V (n + m)) (p : Coeff (order n m (U * F))) :
    orderedTerm n m (U * F) (U *ᵥ c) (U *ᵥ ξ) (thetaEquiv n m hr p) =
      (exp (-π * energy (thetaCenter n m hr c ξ) (order n m (U * F)) [] p) : ℂ) *
        thetaPhase n m hr c ξ p := by
  rw [thetaEnergy_eq]
  rfl

/-- Partial Poisson summation in the explicit enumeration coordinates. -/
theorem theta_explicit (n m : ℕ) {F U : Mat (n + m)} (hf : F.det ≠ 0)
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) (c ξ : V (n + m)) :
    Poisson.theta F c ξ = ((front n m (U * F)).det : ℂ)⁻¹ *
      ∑' p, (exp (-π * energy (thetaCenter n m hr c ξ) (order n m (U * F)) [] p) : ℂ) *
        thetaPhase n m hr c ξ p := by
  obtain ⟨hsum, ht⟩ := partial_triangular hr (U *ᵥ c) (U *ᵥ ξ)
  rw [← theta_rotate hf hu, ht, ← hsum.of_norm.tsum_prod, ← (thetaEquiv n m hr).tsum_eq,
    tsum_congr (thetaTerm_eq n m hr c ξ)]

theorem ordered_energy {R : Mat (n + m)} (hr : Positive R) {u v : List ℝ}
    (hl : lengths (front n m R) = u) (hs : lengths (back n m R) = v)
    (c ξ : V (n + m)) :
    ∃ (center : List ℤ → ℝ) (E : Coeff (v ++ Enumeration.dual u).reverse ≃ Z m × Z n),
      ∀ p, orderedTerm n m R c ξ (E p) =
        (exp (-π * energy center (v ++ Enumeration.dual u).reverse [] p) : ℂ) *
          splitPhase n m R c ξ (E p) := by
  have h := split_energy hr.front_pos hr.back_pos (last n m c) (first n m ξ)
  rw [hs, hl] at h
  obtain ⟨center, E, he⟩ := h
  refine ⟨center, E, fun p => ?_⟩
  rw [he]
  rfl

/-- A concrete interface to `Enumeration.Run.phase_tail_le`. The two
length lists are those of the reduced ordered basis. They contain no
shift or frequency data. -/
theorem theta_energy (n m : ℕ) {F U : Mat (n + m)} (hf : F.det ≠ 0)
    (hu : Uᵀ * U = 1) (hr : Positive (U * F)) {u v : List ℝ}
    (hl : lengths (front n m (U * F)) = u) (hs : lengths (back n m (U * F)) = v)
    (c ξ : V (n + m)) :
    ∃ (center : List ℤ → ℝ) (phase : Coeff (v ++ Enumeration.dual u).reverse → ℂ),
      (∀ p, ‖phase p‖ = 1) ∧
      Poisson.theta F c ξ = ((front n m (U * F)).det : ℂ)⁻¹ *
        ∑' p, (exp (-π * energy center (v ++ Enumeration.dual u).reverse [] p) : ℂ) * phase p := by
  subst u v
  exact ⟨thetaCenter n m hr c ξ, thetaPhase n m hr c ξ, thetaPhase_norm n m hr c ξ,
    theta_explicit n m hf hu hr c ξ⟩

end Energy

section Projection

/-- The first block of columns, in their original order. -/
def left (n m : ℕ) (A : Cols d (n + m)) : Cols d n := A.submatrix id (Fin.castAdd m)

/-- Columns remaining to the right of the chosen prefix. -/
def right (n m : ℕ) (A : Cols d (n + m)) : Cols d m := A.submatrix id (Fin.natAdd n)

/-- Rewrite the column count `n + m` as `m + n`, without reordering columns. -/
def swapSize (n m : ℕ) (A : Cols d (n + m)) : Cols d (m + n) :=
  A.submatrix id (Fin.cast (Nat.add_comm m n))

theorem reversed_blocks (A : Cols d (n + m)) :
    left m n (swapSize n m (revDual A)) = flipCols (right n m (dualBasis A)) ∧
    right m n (swapSize n m (revDual A)) = flipCols (left n m (dualBasis A)) := by
  constructor
  · ext i j
    have he : (Fin.cast (Nat.add_comm m n) (Fin.castAdd n j)).rev = Fin.natAdd n j.rev := by
      ext
      simp [Fin.rev]
      omega
    simp only [left, right, swapSize, revDual, flipCols, submatrix_apply, id_eq, he]
  · ext i j
    have he : (Fin.cast (Nat.add_comm m n) (Fin.natAdd m j)).rev = Fin.castAdd m j.rev := by
      ext
      simp [Fin.rev]
      omega
    simp only [left, right, swapSize, revDual, flipCols, submatrix_apply, id_eq, he]

private theorem block_pair {A : Cols d k} (ha : Full A) (f : Fin n → Fin k) (g : Fin m → Fin k) :
    (A.submatrix id f)ᵀ * (dualBasis A).submatrix id g = (1 : Mat k).submatrix f g := by
  rw [transpose_submatrix]
  change (Aᵀ.submatrix f (Equiv.refl _)) * ((dualBasis A).submatrix (Equiv.refl _) g) = _
  rw [submatrix_mul_equiv, ha.pair]

private theorem left_pair {A : Cols d (n + m)} (ha : Full A) :
    (left n m A)ᵀ * left n m (dualBasis A) = 1 := by
  rw [left, left, block_pair ha, submatrix_one _ (Fin.castAdd_injective _ _)]

private theorem right_pair {A : Cols d (n + m)} (ha : Full A) :
    (right n m A)ᵀ * right n m (dualBasis A) = 1 := by
  rw [right, right, block_pair ha, submatrix_one _ (Fin.natAdd_injective _ _)]

private theorem cross_pair {A : Cols d (n + m)} (ha : Full A) :
    (left n m A)ᵀ * right n m (dualBasis A) = 0 := by
  rw [left, right, block_pair ha]
  ext i j
  have he : Fin.castAdd m i ≠ Fin.natAdd n j := by
    intro h
    have h' := congrArg Fin.val h
    change i.val = n + j.val at h'
    omega
  simp [he]

theorem Full.left {A : Cols d (n + m)} (ha : Full A) : Full (left n m A) := by
  apply full_of_leftInverse (B := DLog.SplitGeometry.left n m (dualBasis A))
  simpa using congrArg Matrix.transpose (left_pair ha)

theorem Full.right {A : Cols d (n + m)} (ha : Full A) : Full (right n m A) := by
  apply full_of_leftInverse (B := DLog.SplitGeometry.right n m (dualBasis A))
  simpa using congrArg Matrix.transpose (right_pair ha)

theorem Full.flip {A : Cols d n} (ha : Full A) : Full (flipCols A) := by
  apply full_of_leftInverse (B := flipCols (dualBasis A))
  unfold flipCols
  rw [transpose_submatrix]
  change ((dualBasis A)ᵀ.submatrix Fin.rev (Equiv.refl _)) *
      (A.submatrix (Equiv.refl _) Fin.rev) = _
  rw [submatrix_mul_equiv, ha.pair', submatrix_one Fin.rev Fin.revPerm.injective]

/-- Projection of each column of `X` onto the orthogonal complement
of the span of the columns of `P`. -/
def projectOff (P : Cols d m) (X : Cols d n) : Cols d n :=
  X - P * ((Pᵀ * P)⁻¹ * (Pᵀ * X))

theorem projectOff_orthogonal {P : Cols d m} (hp : Full P) (X : Cols d n) :
    Pᵀ * projectOff P X = 0 := by
  rw [projectOff, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp), Matrix.one_mul, sub_self]

theorem projectOff_eq {P : Cols d m} (hp : Full P) {X Y : Cols d n}
    (hy : Pᵀ * Y = 0) (hxy : ∃ W : Cols m n, Y = X + P * W) : projectOff P X = Y := by
  obtain ⟨W, hw⟩ := hxy
  have he : X = Y - P * W := eq_sub_iff_add_eq.mpr hw.symm
  unfold projectOff
  rw [he, Matrix.mul_sub, hy, zero_sub, Matrix.mul_neg, ← Matrix.mul_assoc Pᵀ P,
    ← Matrix.mul_assoc (Pᵀ * P)⁻¹, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
    Matrix.one_mul, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]

theorem projectOff_mul (P : Cols d k) (X : Cols d n) (U : Cols n m) :
    projectOff P (X * U) = projectOff P X * U := by
  simp only [projectOff, Matrix.sub_mul, Matrix.mul_assoc]

private theorem split_pair_mul (D A : Cols d (n + m)) (Y : Cols d k) :
    D * (Aᵀ * Y) = left n m D * ((left n m A)ᵀ * Y) +
      right n m D * ((right n m A)ᵀ * Y) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  rfl

private theorem span_prefix {A : Cols d (n + m)} (ha : Full A) :
    dualBasis A * (Aᵀ * revDual (left n m A)) = revDual (left n m A) := by
  have he : dualBasis A * Aᵀ * left n m A = left n m A := by
    have hf : dualBasis A * Aᵀ * A = A := by
      rw [Matrix.mul_assoc, dualBasis, Matrix.mul_assoc,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), Matrix.mul_one]
    exact congrArg (left n m) hf
  rw [← Matrix.mul_assoc, revDual, flipCols_eq,
    show dualBasis (left n m A) = left n m A * (_ : Mat n) by rfl,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]

/-- Pairing the original prefix with the reversed dual gives a zero
block and a reversal matrix. -/
theorem active_pair {A : Cols d (n + m)} (ha : Full A) :
    let E := swapSize n m (revDual A)
    (left n m A)ᵀ * left m n E = 0 ∧ (left n m A)ᵀ * right m n E = J n := by
  dsimp only
  rw [(reversed_blocks A).1, (reversed_blocks A).2, flipCols_eq, flipCols_eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, cross_pair ha, left_pair ha, Matrix.zero_mul,
    Matrix.one_mul]
  trivial

/-- In a dual step the active columns are the last `n` columns. Removing
the component along the first `m` columns leaves exactly the reversed
dual of the original first `n` columns, even for a rectangular basis. -/
theorem active_projection {A : Cols d (n + m)} (ha : Full A) :
    let E := swapSize n m (revDual A)
    projectOff (left m n E) (right m n E) = revDual (left n m A) := by
  dsimp only
  rw [(reversed_blocks A).1, (reversed_blocks A).2]
  apply projectOff_eq ha.dual.right.flip
  · have he : (right n m (dualBasis A))ᵀ * left n m A = 0 := by
      simpa using congrArg Matrix.transpose (cross_pair ha)
    rw [flipCols_eq, transpose_mul, revDual, flipCols_eq,
      show dualBasis (left n m A) = left n m A * (_ : Mat n) by rfl]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (J m)ᵀ _ (left n m A),
      he, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · let W := (right n m A)ᵀ * revDual (left n m A)
    refine ⟨J m * W, ?_⟩
    have h := span_prefix ha
    rw [split_pair_mul, ha.left.reversed_pair, ← flipCols_eq] at h
    rw [← Matrix.mul_assoc (flipCols _) (J m), ← flipCols_eq, flipCols_flipCols]
    exact h.symm


theorem orthogonal_blocks {X : Cols d (n + m)} (hx : Xᵀ * X = 1) :
    (left n m X)ᵀ * left n m X = 1 ∧ (right n m X)ᵀ * right n m X = 1 ∧
    (left n m X)ᵀ * right n m X = 0 := by
  have h : Full X := by simp [Full, hx]
  have hd : dualBasis X = X := by simp [dualBasis, hx]
  simpa only [hd] using And.intro (left_pair h) (And.intro (right_pair h) (cross_pair h))

theorem blocks_mul (X : Cols d (n + m)) {R : Mat (n + m)} (hr : Positive R) :
    left n m (X * R) = left n m X * front n m R ∧
    right n m (X * R) = left n m X * cross n m R + right n m X * back n m R := by
  constructor
  · ext i j
    change (X * R) i (Fin.castAdd m j) = _
    rw [mul_apply, Fin.sum_univ_add]
    have hz (t : Fin m) : R (Fin.natAdd n t) (Fin.castAdd m j) = 0 := by
      apply hr.upper
      change j.val < n + t.val
      omega
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · ext i j
    change (X * R) i (Fin.natAdd n j) = _
    rw [mul_apply, Fin.sum_univ_add]
    rfl

theorem project_suffix {X : Cols d (n + m)} {R : Mat (n + m)} (hx : Xᵀ * X = 1)
    (hr : Positive R) :
    projectOff (left n m (X * R)) (right n m (X * R)) = right n m X * back n m R := by
  have hf : Full (X * R) := by
    rw [Full, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, hx, Matrix.one_mul,
      det_mul, det_transpose]
    exact mul_ne_zero hr.det_pos.ne' hr.det_pos.ne'
  apply projectOff_eq hf.left
  · rw [(blocks_mul X hr).1, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (left n m X)ᵀ,
      (orthogonal_blocks hx).2.2, Matrix.zero_mul, Matrix.mul_zero]
  · refine ⟨-((front n m R)⁻¹ * cross n m R), ?_⟩
    rw [(blocks_mul X hr).1, (blocks_mul X hr).2, Matrix.mul_neg, Matrix.mul_assoc,
      ← Matrix.mul_assoc (front n m R), mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
        hr.front_pos.det_pos.ne'), Matrix.one_mul]
    abel

/-- Gram–Schmidt data for the projected suffix and the reversed dual prefix.
The two triangular factors have exactly the diagonal lists consumed by
`split_energy`. -/
theorem split_qr {X : Cols d (n + m)} {R : Mat (n + m)} (hx : Xᵀ * X = 1)
    (hr : Positive R) :
    projectOff (left n m (X * R)) (right n m (X * R)) = right n m X * back n m R ∧
    (right n m X)ᵀ * right n m X = 1 ∧ Positive (back n m R) ∧
    revDual (left n m (X * R)) = flipCols (left n m X) * dualR (front n m R) ∧
    (flipCols (left n m X))ᵀ * flipCols (left n m X) = 1 ∧
    Positive (dualR (front n m R)) ∧
    lengths (dualR (front n m R)) = Enumeration.dual (lengths (front n m R)) := by
  obtain ⟨hx₁, hx₂, _⟩ := orthogonal_blocks hx
  refine ⟨project_suffix hx hr, hx₂, hr.back_pos, ?_⟩
  rw [(blocks_mul X hr).1]
  exact reversed_qr hx₁ hr.front_pos

end Projection
section Unimodular

abbrev IntMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def castMat (U : IntMat n) : Mat n := (Int.castRingHom ℝ).mapMatrix U

def intJ (n : ℕ) : IntMat n := (1 : IntMat n).submatrix id Fin.rev

theorem intJ_sq (n : ℕ) : intJ n * intJ n = 1 := by
  have he : intJ n * intJ n = (intJ n).submatrix id Fin.rev :=
    mul_submatrix_one (Equiv.refl _) Fin.rev (intJ n)
  rw [he]
  ext i j
  exact congrArg ((1 : IntMat n) i) (Fin.rev_rev j)

theorem intJ_unit (n : ℕ) : IsUnit (intJ n).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact ⟨⟨intJ n, intJ n, intJ_sq n, intJ_sq n⟩, rfl⟩

theorem cast_intJ (n : ℕ) : castMat (intJ n) = J n := by
  ext i j
  simp [castMat, intJ, J, flipCols, Matrix.one_apply]

theorem castMat_regular {U : IntMat n} (hu : IsUnit U.det) : (castMat U).det ≠ 0 := by
  rw [castMat, ← RingHom.map_det]
  exact (hu.map (Int.castRingHom ℝ)).ne_zero

theorem castMat_inv {U : IntMat n} (hu : IsUnit U.det) :
    castMat U⁻¹ = (castMat U)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [castMat, castMat, ← map_mul, mul_nonsing_inv _ hu, map_one]

private theorem cast_mulVec (U : IntMat n) (z : Z n) :
    castMat U *ᵥ (fun i => (z i : ℝ)) = (fun i => ((U *ᵥ z) i : ℝ)) := by
  ext i
  simp [castMat, mulVec, dotProduct]

/-- The set of points in a translated lattice in its original ambient space. -/
def shiftedRange (C : Cols d n) (c : V d) : Set (V d) :=
  Set.range (fun z : Z n => C *ᵥ (fun i => (z i : ℝ)) + c)

theorem range_unimodular (C : Cols d n) {U : IntMat n} (hu : IsUnit U.det) (c : V d) :
    shiftedRange (C * castMat U) c = shiftedRange C c := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨U *ᵥ z, ?_⟩
    dsimp only
    rw [← mulVec_mulVec, cast_mulVec]
  · rintro ⟨z, rfl⟩
    refine ⟨U⁻¹ *ᵥ z, ?_⟩
    dsimp only
    rw [← mulVec_mulVec, cast_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

theorem latticePoint_range_unimodular (F : Mat n) {U : IntMat n} (hu : IsUnit U.det)
    (c : V n) :
    Set.range (Poisson.latticePoint (F * castMat U) c) = Set.range (Poisson.latticePoint F c) :=
  range_unimodular F hu c

/-- The integer column update for a dual reduction. -/
def dualUpdate (U : IntMat n) : IntMat n := (Uᵀ)⁻¹ * intJ n

theorem dualUpdate_unit {U : IntMat n} (hu : IsUnit U.det) : IsUnit (dualUpdate U).det := by
  rw [dualUpdate, det_mul]
  have ht : IsUnit Uᵀ.det := by rw [det_transpose]; exact hu
  exact (isUnit_nonsing_inv_det _ ht).mul (intJ_unit n)

theorem cast_dualUpdate {U : IntMat n} (hu : IsUnit U.det) :
    castMat (dualUpdate U) = ((castMat U)ᵀ)⁻¹ * J n := by
  have ht : IsUnit Uᵀ.det := by rw [det_transpose]; exact hu
  have he : castMat (dualUpdate U) = castMat (Uᵀ)⁻¹ * castMat (intJ n) :=
    map_mul (Int.castRingHom ℝ).mapMatrix _ _
  rw [he, castMat_inv ht, cast_intJ]
  rfl

/-- Returning from a dual reduction is an integer unimodular update
of the original rectangular basis. -/
theorem dual_step_integral {C : Cols d n} (hc : Full C) {U : IntMat n}
    (hu : IsUnit U.det) :
    revDual (dualBasis C * castMat U) = C * castMat (dualUpdate U) ∧
    ∀ c : V d, shiftedRange (revDual (dualBasis C * castMat U)) c = shiftedRange C c := by
  rw [dual_step hc (castMat_regular hu), ← cast_dualUpdate hu]
  exact ⟨rfl, range_unimodular C (dualUpdate_unit hu)⟩

end Unimodular
section Updates

theorem Full.mul {C : Cols d n} (hc : Full C) {A : Mat n} (ha : A.det ≠ 0) :
    Full (C * A) := by
  rw [Full, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ C, det_mul,
    det_transpose, det_mul]
  exact mul_ne_zero ha (mul_ne_zero hc ha)

/-- A dual round carried out on an interval of the original basis.
The earlier fixed columns are `P`, and `Y` consists of all interval
columns before projecting off `P`. The same integer update on `Y`
produces the correct projected suffix for the next round. -/
theorem active_interval (P : Cols d k) (Y : Cols d (n + m))
    (hc : Full (projectOff P Y)) {U : IntMat (n + m)} (hu : IsUnit U.det) :
    let C := projectOff P Y
    let A := dualBasis C * castMat U
    let Y' := Y * castMat (dualUpdate U)
    let E := swapSize n m (projectOff P Y')
    (∀ c, shiftedRange Y' c = shiftedRange Y c) ∧
    projectOff P Y' = revDual A ∧
    projectOff (left m n E) (right m n E) = revDual (left n m A) := by
  dsimp only
  rw [projectOff_mul, ← (dual_step_integral hc hu).1]
  exact ⟨range_unimodular Y (dualUpdate_unit hu), rfl,
    active_projection (hc.dual.mul (castMat_regular hu))⟩

/-- Size reduction amounts to adding integer multiples of earlier
columns to later columns. -/
structure Unitriangular (T : IntMat n) : Prop where
  upper : T.IsUpperTriangular
  diag : ∀ i, T i i = 1

theorem Unitriangular.unit {T : IntMat n} (ht : Unitriangular T) : IsUnit T.det := by
  rw [det_of_isUpperTriangular ht.upper]
  simp [ht.diag]

theorem Unitriangular.diag_cast {T : IntMat n} (ht : Unitriangular T) (i : Fin n) :
    castMat T i i = 1 := by
  simp [castMat, ht.diag]

theorem Unitriangular.positive {T : IntMat n} (ht : Unitriangular T) :
    Positive (castMat T) := by
  refine ⟨?_, fun i => by rw [ht.diag_cast]; exact zero_lt_one⟩
  intro i j hij
  have hz : T i j = 0 := ht.upper hij
  simp [castMat, hz]

theorem Unitriangular.prefix_unit {T : IntMat (n + m)} (ht : Unitriangular T) :
    Unitriangular (T.submatrix (Fin.castAdd m) (Fin.castAdd m)) :=
  ⟨fun {_ _} hij => ht.upper hij, fun i => ht.diag (Fin.castAdd m i)⟩

/-- Every prefix lattice, including the whole lattice, is invariant
under a unit upper triangular integer change of basis. -/
theorem size_reduction_prefix (C : Cols d (n + m)) {T : IntMat (n + m)}
    (ht : Unitriangular T) (c : V d) :
    shiftedRange (left n m (C * castMat T)) c = shiftedRange (left n m C) c := by
  rw [(blocks_mul C ht.positive).1]
  exact range_unimodular _ ht.prefix_unit.unit _

theorem size_reduction_diag {R : Mat n} (hr : Positive R) {T : IntMat n}
    (ht : Unitriangular T) (i : Fin n) : (R * castMat T) i i = R i i := by
  rw [mul_apply, Finset.sum_eq_single i, ht.diag_cast, mul_one]
  · intro j _ hji
    rcases hji.lt_or_gt with hlt | hgt
    · have hz : R i j = 0 := hr.upper hlt
      rw [hz, zero_mul]
    · have hz : castMat T j i = 0 := ht.positive.upper hgt
      rw [hz, mul_zero]
  · simp

/-- The same orthonormal frame works after size reduction, and every
Gram–Schmidt length is unchanged. -/
theorem size_reduction_qr (X : Cols d n) {R : Mat n} (hr : Positive R)
    {T : IntMat n} (ht : Unitriangular T) :
    (X * R) * castMat T = X * (R * castMat T) ∧
    Positive (R * castMat T) ∧ lengths (R * castMat T) = lengths R := by
  refine ⟨Matrix.mul_assoc _ _ _, ⟨hr.upper.mul ht.positive.upper, ?_⟩, ?_⟩
  · intro i
    rw [size_reduction_diag hr ht]
    exact hr.diag i
  · simp only [lengths, size_reduction_diag hr ht]


theorem J_sq (n : ℕ) : J n * J n = 1 := by
  rw [← flipCols_eq, J, flipCols_flipCols]

theorem J_transpose (n : ℕ) : (J n)ᵀ = J n := by
  ext i j
  have he : j = i.rev ↔ i = j.rev := by
    constructor <;> intro h <;> subst_vars <;> simp
  simp only [J, flipCols, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply, he]

theorem revDual_involutive {A : Cols d n} (ha : Full A) :
    revDual (revDual A) = A := by
  have hu : (J n).det ≠ 0 := by
    rw [← cast_intJ]
    exact castMat_regular (intJ_unit n)
  have he : revDual A = dualBasis A * J n := flipCols_eq _
  rw [he, dual_step ha hu, J_transpose, inv_eq_right_inv (J_sq n), J_sq, Matrix.mul_one]

theorem dualR_involutive {R : Mat n} (hr : Positive R) :
    dualR (dualR R) = R := by
  have hx : (1 : Mat n)ᵀ * 1 = 1 := by simp
  have hf : Full ((1 : Mat n) * R) := Full.mul (by simp [Full]) hr.det_pos.ne'
  have he := (reversed_qr (orthogonal_flip hx) (dualR_positive hr)).1
  rw [← (reversed_qr hx hr).1, revDual_involutive hf, flipCols_flipCols, Matrix.one_mul,
    Matrix.one_mul] at he
  exact he.symm

/-- The reversed dual has reciprocal covolume. -/
theorem dualR_det {R : Mat n} (hr : Positive R) :
    (dualR R).det = R.det⁻¹ := by
  rw [det_of_isUpperTriangular (dualR_positive hr).upper, det_of_isUpperTriangular hr.upper]
  simp_rw [dualR_diag hr, ← Finset.prod_inv_distrib]
  exact Equiv.prod_comp Fin.revPerm (fun i => (R i i)⁻¹)

theorem gram_revDual {A : Cols d n} (ha : Full A) :
    ((revDual A)ᵀ * revDual A).det = ((Aᵀ * A).det)⁻¹ := by
  have hx : (dualBasis A)ᵀ * dualBasis A = (Aᵀ * A)⁻¹ := by
    rw [show dualBasis A = A * (Aᵀ * A)⁻¹ by rfl, transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.mul_one,
      transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [revDual, flipCols_eq, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dualBasis A)ᵀ, hx, det_mul, det_mul, det_transpose]
  have hj : (J n).det * (J n).det = 1 := by rw [← det_mul, J_sq, det_one]
  rw [mul_left_comm, hj, mul_one, det_nonsing_inv, Ring.inverse_eq_inv]

end Updates
section Thin

open scoped MatrixOrder in
private theorem gram_square (A : Cols d n) : ∃ B : Mat n, Aᵀ * A = Bᵀ * B := by
  have h : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨B, ?_⟩
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hb

/-- Every independent family of columns has a thin QR factorization,
including when the ambient dimension is larger than the rank. -/
theorem thin_qr {A : Cols d n} (ha : Full A) :
    ∃ (X : Cols d n) (R : Mat n), Xᵀ * X = 1 ∧ Positive R ∧ A = X * R := by
  obtain ⟨B, hb⟩ := gram_square A
  have hdet : B.det ≠ 0 := by
    intro hz
    apply ha
    rw [hb, det_mul, hz, mul_zero]
  obtain ⟨U, hu, hr⟩ := triangularize hdet
  let R := U * B
  have he : Aᵀ * A = Rᵀ * R := by
    rw [hb]
    unfold R
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul]
  have hd : IsUnit R.det := isUnit_iff_ne_zero.mpr hr.det_pos.ne'
  have ht : IsUnit Rᵀ.det := by rw [det_transpose]; exact hd
  refine ⟨A * R⁻¹, R, ?_, hr, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, he,
      Matrix.mul_assoc Rᵀ R, mul_nonsing_inv _ hd, Matrix.mul_one,
      transpose_nonsing_inv, nonsing_inv_mul _ ht]
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]


private theorem pos_upper_orthogonal {T : Mat n} (ht : Positive T) (ho : Tᵀ * T = 1) :
    T = 1 := by
  have hi := inv_eq_left_inv ho
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · have hz : T⁻¹ j i = 0 := inv_upper ht h
    rw [hi, transpose_apply] at hz
    rw [hz, Matrix.one_apply_ne h.ne]
  · subst j
    have hh := inv_diag ht i
    rw [hi, transpose_apply] at hh
    have hs : T i i ^ 2 = 1 := by
      rw [sq]
      calc
        _ = (T i i)⁻¹ * T i i := congrArg (· * T i i) hh
        _ = _ := inv_mul_cancel₀ (ht.diag i).ne'
    rw [Matrix.one_apply_eq]
    rcases sq_eq_one_iff.mp hs with he | he
    · exact he
    · linarith [ht.diag i]
  · have hz : T i j = 0 := ht.upper h
    rw [hz, Matrix.one_apply_ne h.ne']

private theorem pos_ratio {R S : Mat n} (hr : Positive R) (hs : Positive S) :
    Positive (R * S⁻¹) := by
  refine ⟨hr.upper.mul (inv_upper hs), ?_⟩
  intro i
  rw [mul_apply, Finset.sum_eq_single i, inv_diag hs]
  · exact mul_pos (hr.diag i) (inv_pos.mpr (hs.diag i))
  · intro j _ hji
    rcases hji.lt_or_gt with hlt | hgt
    · have hz : R i j = 0 := hr.upper hlt
      rw [hz, zero_mul]
    · have hz : S⁻¹ j i = 0 := inv_upper hs hgt
      rw [hz, mul_zero]
  · simp

theorem gram_unique {R S : Mat n} (hr : Positive R) (hs : Positive S)
    (he : Rᵀ * R = Sᵀ * S) : R = S := by
  have hd : IsUnit S.det := isUnit_iff_ne_zero.mpr hs.det_pos.ne'
  have ht : IsUnit Sᵀ.det := by rw [det_transpose]; exact hd
  have ho : (R * S⁻¹)ᵀ * (R * S⁻¹) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, he, Matrix.mul_assoc Sᵀ S,
      mul_nonsing_inv _ hd, Matrix.mul_one, transpose_nonsing_inv, nonsing_inv_mul _ ht]
  have h := congrArg (· * S) (pos_upper_orthogonal (pos_ratio hr hs) ho)
  rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one, Matrix.one_mul] at h
  exact h

/-- The positive triangular factor and the orthonormal frame are both
unique. Thus the length list is intrinsic to the ordered basis. -/
theorem thin_qr_unique {X Y : Cols d n} {R S : Mat n}
    (hx : Xᵀ * X = 1) (hr : Positive R) (hy : Yᵀ * Y = 1) (hs : Positive S)
    (he : X * R = Y * S) : X = Y ∧ R = S := by
  have hg := congrArg (fun B : Cols d n => Bᵀ * B) he
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, hx, Matrix.one_mul,
    transpose_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc Yᵀ Y, hy, Matrix.one_mul] at hg
  have h := gram_unique hr hs hg
  subst S
  have he' := congrArg (fun Z : Cols d n => Z * R⁻¹) he
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    hr.det_pos.ne'), Matrix.mul_one, Matrix.mul_one] at he'
  exact ⟨he', rfl⟩

/-- Gram–Schmidt lengths expressed by a thin QR factorization. -/
def HasLengths (C : Cols d n) (l : List ℝ) : Prop :=
  ∃ (X : Cols d n) (R : Mat n), Xᵀ * X = 1 ∧ Positive R ∧ C = X * R ∧ lengths R = l

theorem hasLengths_unique {C : Cols d n} (hc : Full C) : ∃! l, HasLengths C l := by
  obtain ⟨X, R, hx, hr, he⟩ := thin_qr hc
  refine ⟨lengths R, ⟨X, R, hx, hr, he, rfl⟩, ?_⟩
  rintro l ⟨Y, S, hy, hs, he', rfl⟩
  exact congrArg lengths (thin_qr_unique hy hs hx hr (he'.symm.trans he)).2

theorem HasLengths.reversed {C : Cols d n} {l : List ℝ} (h : HasLengths C l) :
    HasLengths (revDual C) (Enumeration.dual l) := by
  obtain ⟨X, R, hx, hr, rfl, rfl⟩ := h
  obtain ⟨he, hx', hr', hl⟩ := reversed_qr hx hr
  exact ⟨_, _, hx', hr', he, hl⟩

theorem HasLengths.split {C : Cols d (n + m)} {l : List ℝ} (h : HasLengths C l) :
    ∃ u v : List ℝ, l = u ++ v ∧ u.length = n ∧ v.length = m ∧
      HasLengths (left n m C) u ∧
      HasLengths (projectOff (left n m C) (right n m C)) v ∧
      HasLengths (revDual (left n m C)) (Enumeration.dual u) := by
  obtain ⟨X, R, hx, hr, rfl, rfl⟩ := h
  obtain ⟨hx₁, hx₂, _⟩ := orthogonal_blocks hx
  have hf : HasLengths (left n m (X * R)) (lengths (front n m R)) :=
    ⟨_, _, hx₁, hr.front_pos, (blocks_mul X hr).1, rfl⟩
  refine ⟨lengths (front n m R), lengths (back n m R), ?_, by simp [lengths], by simp [lengths],
    hf, ⟨_, _, hx₂, hr.back_pos, project_suffix hx hr, rfl⟩, hf.reversed⟩
  rw [lengths, List.ofFn_add]
  rfl

theorem HasLengths.size_reduce {C : Cols d n} {l : List ℝ} (h : HasLengths C l)
    {T : IntMat n} (ht : Unitriangular T) : HasLengths (C * castMat T) l := by
  obtain ⟨X, R, hx, hr, rfl, rfl⟩ := h
  obtain ⟨he, hr', hl⟩ := size_reduction_qr X hr ht
  exact ⟨_, _, hx, hr', he, hl⟩

end Thin
end DLog.SplitGeometry
