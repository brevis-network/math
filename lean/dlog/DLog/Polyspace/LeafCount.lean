import DLog.Polyspace.UniformTail
import DLog.Polyspace.CellIntegral
import DLog.ProductStream
import DLog.BallStream

/-!
# Counting the retained integrals

Every leaf consists of a family of windows, a point in the reference
ball for that family, and a cell of the integration grid. The point
set and the grid are chosen independently once the family is fixed.

The index type gives the mathematical sum without imposing a storage
order. The executable fold visits windows, cells and rational lattice
points in nested loops. Its proof switches the two inner sums, using
the independence of the point set from the integration cell.
-/

namespace DLog.LeafCount

open Finset MeasureTheory
open DLog.MovingPoisson (Family referenceBall widths weightedTerm)
open DLog.Precision (bits)
open DLog.RationalGeometry (castVec)
open DLog.Triangular (Z V)
open DLog.UniformTail (Frames gridValue)

variable {d b m n : ℕ}

/-! ## The joint budget charged to the cell indices -/

section Grid

variable {L : Fin d → ℕ}

/-- Flatten the two nonnegative indices on each axis. A coarse axis
contributes two zeros. -/
def flatten (j : CellIntegral.Index d) : Fin (d + d) → ℕ :=
  Fin.append (fun i => (j i).1) (fun i => (j i).2)

theorem flatten_injective : Function.Injective (flatten (d := d)) := by
  intro s t h
  funext i
  apply Prod.ext
  · simpa only [flatten, Fin.append_left] using congrFun h (Fin.castAdd d i)
  · simpa only [flatten, Fin.append_right] using congrFun h (Fin.natAdd d i)

private theorem charge_bound {k : ℕ} (δ : ℕ) (w : ContinuousWindow.Choice b k)
    (j : ℕ × ℕ) (ha : CellIntegral.Allowed w j) :
    (j.1 * δ)^2 + (j.2 * δ)^2 ≤ CellIntegral.charge δ w j := by
  cases w with
  | none =>
    have hj : j = (0,0) := ha
    simp [hj, CellIntegral.charge]
  | some _ => exact le_rfl

theorem index_energy (g : Family b L) (j : CellIntegral.Index d)
    (hj : j ∈ CellIntegral.cells g) :
    ∑ i, (flatten j i * Subdivision.width d (bits b d))^2 ≤ 1024 * bits b d := by
  classical
  have h : CellIntegral.Fits g j := (mem_filter.mp hj).2
  rw [Fin.sum_univ_add]
  simp only [flatten, Fin.append_left, Fin.append_right]
  rw [← sum_add_distrib]
  refine le_trans ?_ h.2
  exact sum_le_sum fun i _ => charge_bound _ _ _ (h.1 i)

/-- Each cell uses at most 2d fine indices. The estimate remains valid
when all but a few axes are coarse. -/
theorem cells_le (g : Family b L) (hd : 0 < d) (hb : 2*d ≤ bits b d) :
    (CellIntegral.cells g).card ≤ 2^(15*d) := by
  rw [← card_image_of_injective _ flatten_injective]
  apply Subdivision.box_count_le hd hb (by omega)
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact index_energy g j hj

theorem bits_lower (hb : 1 ≤ b) (d : ℕ) : 8*d ≤ bits b d := by
  have hc : 8 ≤ Nat.clog 2 (128 * (b+1)) := by
    by_contra! h
    have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (show Nat.clog 2 (128 * (b+1)) ≤ 7 by omega)
    omega
  rw [bits, mul_comm 8]
  exact (Nat.mul_le_mul_left d hc).trans (Nat.le_add_left _ _)

end Grid

/-! ## A single index type for the final sum -/

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}

variable (H : Frames A b L) (c : V n) (z : Z (m + n))

/-- In each family, the same reference lattice points occur for every cell. -/
abbrev Index :=
  Σ g : Family b L, ↥(referenceBall (H g) c z) × ↥(CellIntegral.cells g)

theorem card_eq :
    (univ : Finset (Index H c z)).card =
      ∑ g : Family b L, (referenceBall (H g) c z).card * (CellIntegral.cells g).card := by
  simp only [card_univ, Index, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]

/-- The families cost at most 2λ bits in the exponent. Joint subdivision
costs at most 15D ≤ 2λ, and the reference ball costs at most 4λ. -/
theorem card_le (hl : ∀ i, 0 < L i) (hd : 1 ≤ m + n) (hb : m + n ≤ 2*b)
    (hv : ∏ i, L i ≤ 2^(2*b)) :
    (univ : Finset (Index H c z)).card ≤ 2^(8 * bits b (m+n)) := by
  let t := bits b (m+n)
  have hd' := bits_lower (b := b) (by omega) (m+n)
  have h₁ : ∀ g : Family b L,
      (referenceBall (H g) c z).card * (CellIntegral.cells g).card ≤ 2^(4*t) * 2^(2*t) := by
    intro g
    refine Nat.mul_le_mul (UniformTail.reference_card_le (H g) c z hd hb) ?_
    exact (cells_le g hd (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (show 15 * (m+n) ≤ 2*t by unfold t; omega))
  rw [card_eq]
  refine (sum_le_card_nsmul univ _ (2^(4*t) * 2^(2*t)) (fun g _ => h₁ g)).trans ?_
  rw [card_univ, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (ContinuousWindow.group_budget hl hv)).trans_eq ?_
  rw [← pow_add, ← pow_add]
  congr 1
  unfold t
  omega

/-- The determinant factor, cell volume, and integral on the unit cube.
Its second half includes one dummy coordinate for each coarse term. -/
noncomputable def value (i : Index H c z) : ℂ :=
  let g := i.1
  let q := i.2.1.val
  let j := i.2.2.val
  (WindowTheta.det m n (castVec (widths g)) : ℂ) * ((H g).volume : ℂ)⁻¹ *
    (CellIntegral.jacobian g : ℂ) *
    (∫ x in Set.Icc (0 : CellIntegral.Cube (m+n)) 1,
      weightedTerm (H g) c z q (CellIntegral.param g j x))

/-- The exact integral of the truncated lattice sum decomposes over
the retained grid into the leaf sum used in the rounding argument. -/
theorem gridValue_eq_sum (hd : 0 < m + n) :
    gridValue H c z = ∑ i : Index H c z, value H c z i := by
  rw [UniformTail.gridValue, Fintype.sum_sigma]
  refine sum_congr rfl fun g _ => ?_
  rw [MovingPoisson.finiteKernel_integral, Fintype.sum_prod_type, mul_sum,
    ← sum_coe_sort (referenceBall (H g) c z)]
  refine sum_congr rfl fun q _ => ?_
  rw [CellIntegral.integral_eq hd g _ (MovingPoisson.weightedTerm_integrable (H g) c z q),
    mul_sum, ← sum_coe_sort (CellIntegral.cells g)]
  refine sum_congr rfl fun j _ => ?_
  simp only [value, mul_assoc]

/-! ## Realizing the cell sum by the charged traversal -/

section Stream

variable {D : ℕ} {K : Fin D → ℕ} (g : Family b K)

def fineAxes : Finset (Fin D) := univ.filter fun i => (g i).isSome

abbrev fsize := (fineAxes g).card

/-- Fine axes in digit order. Each has two positive indices, and no
integer has to be generated for a coarse axis. -/
def position : Fin (fsize g) ≃o ↥(fineAxes g) := (fineAxes g).orderIsoOfFin rfl

theorem fine_iff (i : Fin D) : i ∈ fineAxes g ↔ (g i).isSome = true := by
  simp [fineAxes]

theorem coarse_eq (i : Fin D) (hi : i ∉ fineAxes g) : g i = none := by
  rw [fine_iff] at hi
  cases h : g i with
  | none => rfl
  | some _ => simp [h] at hi

theorem fine_exists (i : Fin D) (hi : i ∈ fineAxes g) : ∃ a, g i = some a :=
  Option.isSome_iff_exists.mp ((fine_iff g i).mp hi)

def pack (j : CellIntegral.Index D) : Fin (fsize g + fsize g) → ℕ :=
  Fin.append (fun i => (j (position g i)).1) (fun i => (j (position g i)).2)

def unpack (t : Fin (fsize g + fsize g) → ℕ) : CellIntegral.Index D :=
  fun i =>
    if hi : i ∈ fineAxes g then
      let k := (position g).symm ⟨i,hi⟩
      (t (Fin.castAdd _ k), t (Fin.natAdd _ k))
    else (0,0)

theorem unpack_pack (j : CellIntegral.Index D)
    (ha : ∀ i, CellIntegral.Allowed (g i) (j i)) :
    unpack g (pack g j) = j := by
  ext i
  all_goals
    by_cases hi : i ∈ fineAxes g
    · simp only [unpack, dif_pos hi, pack, Fin.append_left, Fin.append_right,
        OrderIso.apply_symm_apply]
    · have h := ha i
      rw [coarse_eq g i hi, CellIntegral.Allowed] at h
      simp [unpack, hi, h]

theorem pack_unpack (t : Fin (fsize g + fsize g) → ℕ) :
    pack g (unpack g t) = t := by
  funext i
  induction i using Fin.addCases with
  | left k =>
    simp only [pack, Fin.append_left, unpack, dif_pos (position g k).property,
      Subtype.coe_eta, OrderIso.symm_apply_apply]
  | right k =>
    simp only [pack, Fin.append_right, unpack, dif_pos (position g k).property,
      Subtype.coe_eta, OrderIso.symm_apply_apply]

theorem total_charge (δ : ℕ) (j : CellIntegral.Index D) :
    ∑ i, CellIntegral.charge δ (g i) (j i) = D - fsize g + ∑ i, (pack g j i * δ)^2 := by
  rw [← sum_compl_add_sum (fineAxes g)]
  congr 1
  · calc
      _ = ∑ _i ∈ (fineAxes g)ᶜ, 1 := by
        exact sum_congr rfl fun i hi => by rw [coarse_eq g i (mem_compl.mp hi)]; rfl
      _ = D - fsize g := by simp [card_compl, fsize]
  · rw [Fin.sum_univ_add]
    simp only [pack, Fin.append_left, Fin.append_right]
    rw [← sum_add_distrib, ← sum_coe_sort (fineAxes g)]
    symm
    refine Fintype.sum_equiv (position g).toEquiv _ _ ?_
    intro i
    have h : ∃ a, g (position g i) = some a :=
      fine_exists g _ (position g i).property
    obtain ⟨a,ha⟩ := h
    change _ = CellIntegral.charge δ (g (position g i)) (j (position g i))
    rw [ha]
    rfl

theorem positive_pack {j : CellIntegral.Index D}
    (ha : ∀ i, CellIntegral.Allowed (g i) (j i)) (i : Fin (fsize g + fsize g)) :
    1 ≤ pack g j i := by
  have hp (k : Fin (fsize g)) : 0 < (j (position g k)).1 ∧ 0 < (j (position g k)).2 := by
    obtain ⟨a,he⟩ := fine_exists g _ (position g k).property
    have h := ha (position g k)
    rw [he, CellIntegral.Allowed] at h
    exact h
  induction i using Fin.addCases with
  | left k =>
    rw [pack, Fin.append_left]
    exact (hp k).1
  | right k =>
    rw [pack, Fin.append_right]
    exact (hp k).2

theorem allowed_unpack {t : Fin (fsize g + fsize g) → ℕ} (ha : ∀ k, 1 ≤ t k) (i : Fin D) :
    CellIntegral.Allowed (g i) (unpack g t i) := by
  by_cases hi : i ∈ fineAxes g
  · obtain ⟨a,he⟩ := fine_exists g i hi
    rw [he, CellIntegral.Allowed, unpack, dif_pos hi]
    exact ⟨ha _,ha _⟩
  · rw [coarse_eq g i hi, CellIntegral.Allowed, unpack, dif_neg hi]

def slabs :=
  Subdivision.tuples 1 (ContinuousWindow.gridWidth b D) (2 * fsize g)
    (1024 * bits b D - (D - fsize g))

theorem mem_slabs (hD : 0 < D) (hb : 1 ≤ b) (t : Fin (fsize g + fsize g) → ℕ) :
    List.ofFn t ∈ slabs g ↔
      (∀ k, 1 ≤ t k) ∧ D - fsize g + ∑ i, (t i * ContinuousWindow.gridWidth b D)^2 ≤
        1024 * bits b D := by
  have hh := bits_lower hb D
  have hp := Subdivision.width_pos hD (by omega : 2 * D ≤ bits b D)
  rw [slabs, two_mul]
  exact Subdivision.mem_cells hp (by omega) t

def encode (j : CellIntegral.Index D) := List.ofFn (pack g j)

def decode (xs : List ℕ) : CellIntegral.Index D :=
  unpack g (fun k => xs.getD k 0)

theorem decode_ofFn (t : Fin (fsize g + fsize g) → ℕ) :
    decode g (List.ofFn t) = unpack g t := by
  unfold decode
  congr 1
  funext i
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem encode_mem (hD : 0 < D) (hb : 1 ≤ b) {j : CellIntegral.Index D}
    (hj : j ∈ CellIntegral.cells g) :
    encode g j ∈ slabs g := by
  have h := (CellIntegral.mem_cells hD).mp hj
  rw [encode, mem_slabs g hD hb]
  exact ⟨positive_pack g h.1, (total_charge g _ j).symm.le.trans h.2⟩

theorem decode_encode (hD : 0 < D) {j : CellIntegral.Index D}
    (hj : j ∈ CellIntegral.cells g) : decode g (encode g j) = j := by
  rw [encode, decode_ofFn]
  exact unpack_pack g j ((CellIntegral.mem_cells hD).mp hj).1

private theorem as_vector (hD : 0 < D) (hb : 1 ≤ b) {xs : List ℕ} (hx : xs ∈ slabs g) :
    ∃ t : Fin (fsize g + fsize g) → ℕ, xs = List.ofFn t := by
  have hh := bits_lower hb D
  have hp : 0 < ContinuousWindow.gridWidth b D :=
    Subdivision.width_pos hD (by omega : 2 * D ≤ bits b D)
  have hn : xs.length = fsize g + fsize g := by
    rw [← two_mul]
    exact ((Subdivision.mem_tuples hp).mp hx).1
  refine ⟨fun k => xs.getD k 0, ?_⟩
  apply List.ext_getElem (by rw [List.length_ofFn, hn])
  intro i hi hj
  rw [List.getElem_ofFn]
  exact (List.getD_eq_getElem xs _ hi).symm

theorem decode_mem (hD : 0 < D) (hb : 1 ≤ b) {xs : List ℕ} (hx : xs ∈ slabs g) :
    decode g xs ∈ CellIntegral.cells g := by
  obtain ⟨t,rfl⟩ := as_vector g hD hb hx
  obtain ⟨h,hcost⟩ := (mem_slabs g hD hb t).mp hx
  rw [decode_ofFn, CellIntegral.mem_cells hD]
  refine ⟨allowed_unpack g h, ?_⟩
  rw [total_charge, pack_unpack]
  exact hcost

theorem encode_decode (hD : 0 < D) (hb : 1 ≤ b) {xs : List ℕ} (hx : xs ∈ slabs g) :
    encode g (decode g xs) = xs := by
  obtain ⟨t,rfl⟩ := as_vector g hD hb hx
  rw [encode, decode_ofFn, pack_unpack]

theorem cells_card_eq (hD : 0 < D) (hb : 1 ≤ b) :
    (CellIntegral.cells g).card = (slabs g).card :=
  card_bij' (fun j _ => encode g j) (fun x _ => decode g x)
    (fun _ hj => encode_mem g hD hb hj) (fun _ hx => decode_mem g hD hb hx)
    (fun _ hj => decode_encode g hD hj) (fun _ hx => encode_decode g hD hb hx)

variable {M : Type*} [AddCommMonoid M]

def scan (f : CellIntegral.Index D → M) :=
  Subdivision.walk 1 (ContinuousWindow.gridWidth b D) (2 * fsize g)
    (1024 * bits b D - (D - fsize g)) (fun xs => f (decode g xs))

theorem scan_eq (hD : 0 < D) (hb : 1 ≤ b) (f : CellIntegral.Index D → M) :
    scan g f =
      (∑ j ∈ CellIntegral.cells g, f j,
       Subdivision.visits 1 (ContinuousWindow.gridWidth b D) (2 * fsize g)
        (1024 * bits b D - (D - fsize g))) := by
  rw [scan, Subdivision.walk_eq]
  congr 1
  refine sum_bij' (fun xs _ => decode g xs) (fun j _ => encode g j)
    (fun _ hx => decode_mem g hD hb hx) (fun _ hj => encode_mem g hD hb hj)
    (fun _ hx => encode_decode g hD hb hx) (fun _ hj => decode_encode g hD hj) ?_
  exact fun _ _ => rfl

theorem scan_count (hD : 0 < D) (hb : 1 ≤ b) (f : CellIntegral.Index D → M) :
    (scan g f).2 ≤ (2 * D + 1) * 2^(15 * D) := by
  rw [scan_eq g hD hb]
  have hf : fsize g ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hl := bits_lower hb D
  refine (Subdivision.visits_le hD (by omega : 2 * D ≤ bits b D)
    (Nat.mul_le_mul_left 2 hf) (Nat.sub_le _ _) 1).trans ?_
  exact Nat.mul_le_mul_right _ (by omega)

end Stream

section Direct

open DLog.RationalGeometry (QMat QV)
open DLog.MovingPoisson (directFold directFrame)

variable {L' : Fin (d + d) → ℕ} {M : Type*} [AddCommMonoid M]

/-- The rational reference ball via a tail-recursive sweep of each
integer interval. No list of all children or points is constructed. -/
def ballFold (A : QMat d) (c : QV d) (z : Z (d+d)) (g : Family b L')
    (f : List ℤ → M) :=
  let I := MovingPoisson.referenceInput A c z g (Direct.changes d A (widths g))
  BallStream.fold I.center f I.sq (MovingPoisson.radiusSquare b (d+d)) [] 0

theorem ballFold_eq (A : QMat d) (c : QV d) (z : Z (d+d)) (g : Family b L')
    (f : List ℤ → M) :
    ballFold A c z g f = directFold A c z g f := by
  let I := MovingPoisson.referenceInput A c z g (Direct.changes d A (widths g))
  unfold ballFold
  rw [BallStream.fold_eq I.center _ I.sq (MovingPoisson.radiusSquare b (d+d)) (z := []) rfl,
    zero_add]
  rfl

/-- At a fixed window family, process one cell at a time. The inner loop
ranges over integer coefficients in the same reduced frame, independent
of the cell. The user of the fold supplies the function on one leaf. -/
def directScan (A : QMat d) (c : QV d) (z : Z (d+d)) (g : Family b L')
    (f : List ℤ → CellIntegral.Index (d+d) → M) :=
  scan g (fun j => ballFold A c z g (fun q => f q j))

theorem directScan_eq (A : QMat d) (c : QV d) (z : Z (d+d))
    (hl : ∀ i, 0 < L' i) (hd : 0 < d) (hb : 1 ≤ b) (g : Family b L')
    (f : List ℤ → CellIntegral.Index (d+d) → M) :
    (directScan A c z g f).1 =
      ∑ q ∈ referenceBall (directFrame A hl g) (castVec c) z,
        ∑ j ∈ CellIntegral.cells g, f (ExactBall.coordinates _ q) j := by
  rw [directScan, scan_eq g (by omega) hb, sum_comm (s := referenceBall _ _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [ballFold_eq]
  exact MovingPoisson.directFold_eq A c z hl g (fun q => f q j)

/-- Summing all the cell and lattice traversals computes exactly the sum
over the dependent leaf index. This applies to integer numerators, costs
and values in any additive commutative monoid. -/
theorem family_scan_eq (A : QMat d) (c : QV d) (z : Z (d+d))
    (hl : ∀ i, 0 < L' i) (hd : 0 < d) (hb : 1 ≤ b)
    (f : Family b L' → List ℤ → CellIntegral.Index (d+d) → M) :
    ∑ g : Family b L', (directScan A c z g (f g)).1 =
      ∑ i : Index (directFrame A hl (b := b)) (castVec c) z,
        f i.1 (ExactBall.coordinates _ i.2.1.val) i.2.2.val := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun g _ => ?_
  rw [directScan_eq A c z hl hd hb, Fintype.sum_prod_type,
    ← sum_coe_sort (referenceBall _ _ _)]
  exact sum_congr rfl fun q _ => (sum_coe_sort _ _).symm

end Direct

section Outer

open DLog.RationalGeometry (QMat QV)
open DLog.MovingPoisson (directFrame)

variable {M : Type} [AddCommMonoid M]

/-- Visit one family of scale and sign choices at a time. Keeping the
finite set of choices for the current axis suffices. -/
def families (b : ℕ) : (D : ℕ) → (L : Fin D → ℕ) → (Family b L → M) → M
  | 0, _, f => f (fun i => Fin.elim0 i)
  | D+1, L, f =>
    ProductStream.accumulate (univ : Finset (ContinuousWindow.Choice b (L 0))) fun a =>
      families b D (fun i => L i.succ)
        (fun v => f (Fin.cons (α := fun i => ContinuousWindow.Choice b (L i)) a v))

theorem families_eq (b D : ℕ) (L : Fin D → ℕ) (f : Family b L → M) :
    families b D L f = ∑ g : Family b L, f g := by
  induction D with
  | zero =>
    rw [families, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ D ih =>
    rw [families, ProductStream.accumulate_eq,
      ← Equiv.sum_comp (Fin.consEquiv (n := D) (fun i => ContinuousWindow.Choice b (L i))) f,
      Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => ih _ _

variable {L' : Fin (d + d) → ℕ}

/-- Executable nested traversal for a supplied leaf function. The outer
recursion selects the windows, the middle recursion selects the fine cell
indices, and the inner recursion visits the rational ball. -/
def familyScan (A : QMat d) (c : QV d) (z : Z (d+d))
    (f : Family b L' → List ℤ → CellIntegral.Index (d+d) → M) : M :=
  families b (d+d) L' fun g => (directScan A c z g (f g)).1

theorem familyScan_eq (A : QMat d) (c : QV d) (z : Z (d+d))
    (hl : ∀ i, 0 < L' i) (hd : 0 < d) (hb : 1 ≤ b)
    (f : Family b L' → List ℤ → CellIntegral.Index (d+d) → M) :
    familyScan A c z f =
      ∑ i : Index (directFrame A hl (b := b)) (castVec c) z,
        f i.1 (ExactBall.coordinates _ i.2.1.val) i.2.2.val := by
  rw [familyScan, families_eq]
  exact family_scan_eq A c z hl hd hb f

/-- Use the same concrete basis change to prepare the ball and to construct
each leaf. The parameter is passed as data before either inner loop. -/
@[noinline] def prepared (A : QMat d) (c : QV d) (z : Z (d+d))
    (g : Family b L') (C : RationalFrameSum.Change d d)
    (f : RationalFrameSum.Change d d → List ℤ → CellIntegral.Index (d+d) → M) : M :=
  let I := MovingPoisson.referenceInput A c z g C
  let leaf := f C
  (scan g fun j => BallStream.fold I.center (fun q => leaf q j)
    I.sq (MovingPoisson.radiusSquare b (d+d)) [] 0).1

/-- The executable path shares one reduction across all cells and
lattice points in each family, including the leaf coefficient calculation. -/
def familyScanWith (A : QMat d) (c : QV d) (z : Z (d+d))
    (f : Family b L' → RationalFrameSum.Change d d → List ℤ →
      CellIntegral.Index (d+d) → M) : M :=
  families b (d+d) L' fun g =>
    prepared A c z g (Direct.changes d A (widths g)) (f g)

theorem familyScanWith_eq (A : QMat d) (c : QV d) (z : Z (d+d))
    (f : Family b L' → RationalFrameSum.Change d d → List ℤ →
      CellIntegral.Index (d+d) → M) :
    familyScanWith A c z f =
      familyScan A c z (fun g => f g (Direct.changes d A (widths g))) := rfl

end Outer

/-! ## Signed-pair checks for each nested loop -/

-- Two axes of length one have 21 choices each at this precision.
#guard (families 1 2 (fun _ => 1) (fun _ => ((1 : ℤ), (-2 : ℤ)))) == (441, -882)

-- A single fine axis gives 1,650 retained cells and 1,697 visits.
-- The sum of the difference of the two indices vanishes by symmetry.
private def testFine : Family 8 (fun _ : Fin 1 => 1) :=
  fun _ => some ((false, ⟨0, by
    change 0 < PairProducts.levels (ContinuousWindow.precision 8) 1
    decide⟩), false)

#guard (scan testFine (fun j => ((1 : ℤ), ((j 0).1 : ℤ) - (j 0).2))) == ((1650, 0), 1697)

-- One coarse rectangle with 702 lattice points in its reference ball.
#guard (directScan (b := 8) (L' := fun i => if i.val = 0 then 1 else 8192)
  (0 : RationalGeometry.QMat 1) 0 0 (fun _ => none)
  (fun _ _ => ((1 : ℤ), (-2 : ℤ)))) == ((702, -1404), 1)

-- The empty product is the base case of all three traversals.
#guard (familyScan (b := 1) (L' := fun _ => 1) (0 : RationalGeometry.QMat 0)
  0 0 (fun _ _ _ => ((3 : ℤ), (-5 : ℤ)))) == (3, -5)

#guard (familyScanWith (b := 1) (L' := fun _ => 1) (0 : RationalGeometry.QMat 0)
  0 0 (fun _ _ _ _ => ((3 : ℤ), (-5 : ℤ)))) == (3, -5)

end DLog.LeafCount
