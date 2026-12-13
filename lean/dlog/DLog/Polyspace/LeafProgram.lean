import DLog.Polyspace.RationalQuadratic

/-!
# Constructing the integration data by rational arithmetic

The input to one leaf is a bilinear phase, a digit box, a choice of
windows, an integer traversal path and a pair of grid indices per axis.
All matrix and vector operations in the constructor use rationals.
The orthogonal frame occurs only in the proof of agreement.

Use 'leafWith' when a basis change is already available for a family
of windows, or 'leaf' to obtain it directly from the widths. Both
constructors are executable. The final quadrature itself is separate.
-/

namespace DLog.LeafProgram

open Finset Matrix
open DLog.Triangular (Z)
open DLog.RationalGeometry (QCols QMat QV castVec castMatrix)
open DLog.RationalFrameSum (Change ofFrame)
open DLog.MovingPoisson (Family widths basisQ shiftQ frequencyQ directFrame directFrame_spec)
open DLog.RationalQuadratic (matOf linearOf matOf_symm paramQ)
open DLog.IntegralError (GaussianRat Leaf)
open DLog.Precision (Frame bits)
open DLog.CellIntegral (Index)

variable {b m n d : ℕ}

section ChangeData

variable {L : Fin (m+n) → ℕ} (A : QCols m n) (c : QV n) (z : Z (m+n))
  (g : Family b L) (C : Change m n) (xs : List ℤ) (j : Index (m+n))

def angle (s : QV (m+n)) : ℚ :=
  RationalGeometry.angle C.k C.l (basisQ A g C) (shiftQ c z g C s)
    (frequencyQ z g C s) (RationalSum.unpack C.k C.l xs)

def energy (s : QV (m+n)) : ℚ :=
  RationalGeometry.energy C.k C.l (basisQ A g C) (shiftQ c z g C s)
    (frequencyQ z g C s) (RationalSum.unpack C.k C.l xs)

/-- Evaluate the unscaled polynomial at a rational point. -/
def sample (x : QV ((m+n)+(m+n))) : GaussianRat :=
  let s := fun i => (paramQ g j x i).1
  let t := fun i => (paramQ g j x i).2
  ⟨-energy A c z g C xs s - PhaseIncrement.dampingQ g s t,
    2 * (angle A c z g C xs s - angle A c z g C xs 0)⟩

def square : ℚ :=
  (CellIntegral.jacobian g : ℚ)^2 * (∏ i, LeafCoefficient.weight (g i)) *
    (RationalProducts.det m n (widths g))^2 / RationalGeometry.gram C.k C.l (basisQ A g C)

def phase : ℚ := (∑ i, LeafCoefficient.turn (g i)) + angle A c z g C xs 0

/-- The same basis change may be used for every cell and lattice point
in this family. -/
def leafWith : Leaf :=
  let F := sample A c z g C xs j
  ⟨(m+n)+(m+n), matOf F, matOf_symm F, linearOf F, F 0,
    square A g C, phase A c z g C xs, 2^20*bits b (m+n)⟩

end ChangeData

section Direct

variable {L : Fin (d+d) → ℕ} (A : QMat d) (c : QV d) (z : Z (d+d))
  (g : Family b L)

def leaf (xs : List ℤ) (j : Index (d+d)) : Leaf :=
  leafWith A c z g (Direct.changes d A (widths g)) xs j

end Direct


section Agreement

variable {L : Fin (m+n) → ℕ} (A : QCols m n) (c : QV n) (z : Z (m+n))
  (g : Family b L) (H : Frame.{0} (castMatrix A) (castVec (widths g)))
  (q : H.Point) (j : Index (m+n))

/-- The traversal lists are read in the reversed dual and suffix order
of the chosen frame. -/
theorem angle_eq (s : QV (m+n)) :
    angle A c z g (ofFrame H) (ExactBall.coordinates _ q) s =
      PhaseIncrement.angleQ A g H c z q s := by
  have h : RationalSum.unpack H.k H.l (ExactBall.coordinates _ q) = H.coeffEquiv q :=
    RationalSum.unpack_coordinates H.k H.l H.triangular q
  rw [PhaseIncrement.angleQ, ← h]
  rfl

theorem energy_eq (s : QV (m+n)) :
    energy A c z g (ofFrame H) (ExactBall.coordinates _ q) s =
      PhaseIncrement.energyQ A g H c z q s := by
  have h : RationalSum.unpack H.k H.l (ExactBall.coordinates _ q) = H.coeffEquiv q :=
    RationalSum.unpack_coordinates H.k H.l H.triangular q
  rw [PhaseIncrement.energyQ, ← h]
  rfl

theorem sample_eq :
    sample A c z g (ofFrame H) (ExactBall.coordinates _ q) j =
      RationalQuadratic.sample A g H c z q j := by
  funext x
  simp only [sample, angle_eq, energy_eq]
  rfl

theorem square_eq :
    square A g (ofFrame H) = LeafCoefficient.square A g H := rfl

theorem phase_eq :
    phase A c z g (ofFrame H) (ExactBall.coordinates _ q) =
      LeafCoefficient.phase A g H c z q := by
  rw [phase, angle_eq]
  rfl

theorem leafWith_eq :
    leafWith A c z g (ofFrame H) (ExactBall.coordinates _ q) j =
      RationalQuadratic.data A g H c z q j := by
  unfold leafWith
  simp only [sample_eq A c z g H q j, phase_eq A c z g H q]
  rfl

end Agreement

section Direct

variable {L : Fin (d+d) → ℕ} (A : QMat d) (c : QV d) (z : Z (d+d))
  (g : Family b L) (hl : ∀ i, 0 < L i) (q : (directFrame A hl g).Point) (j : Index (d+d))

/-- Agreement with the mathematical leaf for the actual rational solver. -/
theorem leaf_eq :
    leaf A c z g (ExactBall.coordinates _ q) j =
      RationalQuadratic.data A g (directFrame A hl g) c z q j := by
  rw [leaf, directFrame_spec A hl g]
  exact leafWith_eq A c z g _ q j

end Direct

/-- The reference implementation can choose a smaller Taylor degree from
the actual rational coefficient sizes. The exact integral is unchanged. -/
def adaptive (ℓ : ℕ) (l : Leaf) : Leaf :=
  {l with degree := l.adaptiveDegree ℓ}

theorem adaptive_exact (ℓ : ℕ) (l : Leaf) : (adaptive ℓ l).exact = l.exact := rfl

theorem adaptive_valid {ℓ : ℕ} {l : Leaf} (hℓ : 0 < ℓ) (h : l.Valid ℓ) :
    (adaptive ℓ l).Valid ℓ := by
  obtain ⟨_, hq, _⟩ := h.size
  exact IntegralError.Leaf.valid_adaptive hℓ h.positive h.magnitude hq.re hq.global rfl

theorem adaptive_degree (ℓ : ℕ) (hℓ : 0 < ℓ) (l : Leaf) :
    (adaptive ℓ l).degree ≤ 2^20 * ℓ := (l.degree_spec hℓ).2

end DLog.LeafProgram


/-! ## Small checks of the rational constructor

The skew phase has a nonzero imaginary off-diagonal entry after
the partial Poisson transformation. The first test has one coarse
axis on each side. The last test uses the two fine corrections.
These tests stop before integration.
-/

section

open DLog DLog.MovingPoisson DLog.RationalGeometry DLog.IntegralError

private def coarseLeaf : Leaf :=
  LeafProgram.leaf (0 : QMat 1) 0 0 (b := 3) (L := fun _ => 1)
    (fun _ => none) [0,0] (fun _ => (0,0))

#guard
  (coarseLeaf.dim,coarseLeaf.square,coarseLeaf.phase,coarseLeaf.c.re,coarseLeaf.c.im) ==
    (4,1,0,-1/4,0)

#guard (LeafProgram.adaptive (Precision.bits 3 2) coarseLeaf).degree == 5375

private def skewLeaf : Leaf :=
  LeafProgram.leaf (fun _ _ => 2/5 : QMat 1) (fun _ => 1/5) (fun _ => 1)
    (b := 4) (L := fun _ => 4) (fun _ => none) [1,1] (fun _ => (0,0))

#guard
  (skewLeaf.square,skewLeaf.c.re,List.ofFn (fun i => (skewLeaf.u i).im)) ==
    (1600/89,-290/89,[-110/89,130/89,0,0])

#guard
  List.ofFn (fun i => List.ofFn (fun j => (skewLeaf.A i j).im)) ==
    [[0,-40/89,0,0],[-40/89,0,0,0],[0,0,0,0],[0,0,0,0]]

private def fineFamily : Family 3 (fun _ : Fin (1+1) => 1) :=
  fun _ => some ((true, ⟨0, by
    change 0 < PairProducts.levels (ContinuousWindow.precision 3) 1
    decide⟩), false)

private def fineLeaf : Leaf :=
  LeafProgram.leaf (fun _ _ => 1/3 : QMat 1) (fun _ => 1/5) 0 fineFamily [0,1]
    (fun _ => (1,2))

#guard
  (fineLeaf.square, fineLeaf.phase, fineLeaf.c.re, List.ofFn (fun i => (fineLeaf.u i).re)) ==
    (256/9,1,-14/3,[4/3,-20/3,-8/3,-8/3])

end
