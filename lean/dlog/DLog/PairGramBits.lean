import DLog.PairInputBits
import DLog.PairRationalGram

/-!
# Bit lengths for rational square completion

Start from a common height bound on the elementary grid parameters.
All completed data have polynomial bit lengths, including the constant
term and the rational determinant.
-/

namespace DLog.PairRows

open Matrix Finset
open RationalGeometry (QMat QV)
open PairGram (Data Output)

variable {d m H J : ℕ}

theorem height_zero (H : ℕ) : Height 0 H :=
  (show Height 0 0 by norm_num [Height]).mono (Nat.zero_le _)

theorem height_one (H : ℕ) : Height 1 H :=
  (show Height 1 0 by norm_num [Height]).mono (Nat.zero_le _)

theorem height_two : Height 2 1 := by norm_num [Height]

theorem Height.sub {q r : ℚ} (hq : Height q H) (hr : Height r J) :
    Height (q - r) (H + J + 1) := by rw [sub_eq_add_neg]; exact hq.add hr.neg

theorem Height.square {q : ℚ} (h : Height q H) : Height (q ^ 2) (2 * H) := by
  rw [sq, two_mul]
  exact h.mul h

private theorem height_single {x : ℚ} (h : Height x H) (i j r s : Fin d) :
    Height (Matrix.single i j x r s) H := by
  rw [Matrix.single_apply]
  split
  · exact h
  · exact height_zero _

private theorem height_vector_single {x : ℚ} (h : Height x H) (i r : Fin d) :
    Height ((Pi.single i x : QV d) r) H := by
  rw [Pi.single_apply]
  split
  · exact h
  · exact height_zero _

theorem height_dot {u v : QV d} (hu : Coordinates u H) (hv : Coordinates v J) :
    Height (u ⬝ᵥ v) (d * (H + J + 1)) := by
  simpa only [card_univ, Fintype.card_fin, dotProduct] using
    Height.sum univ (fun i => (hu i).mul (hv i))

section Block

private theorem block_height {a c u v : ℚ} (ha : Height a H) (hc : Height c H)
    (hu : Height u H) (hv : Height v H) (i j : Fin d) :
    Entries (Data.block i j a c u v) (14 * H + 3) := by
  intro r s
  rw [Data.block, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
  exact (((height_single (ha.square.mul hu.square) i i r s).add
    (height_single (ha.square.mul hv.square) j j r s)).sub
    ((height_single ((hc.mul hu).mul hv) i j r s).add
      (height_single ((hc.mul hu).mul hv) j i r s))).mono (by omega)

private theorem linear_height {a c u v s t : ℚ} (ha : Height a H) (hc : Height c H)
    (hu : Height u H) (hv : Height v H) (hs : Height s H) (ht : Height t H) (i j : Fin d) :
    Coordinates (Data.firstOrder i j a c u v s t) (14 * H + 3) := by
  intro r
  rw [Data.firstOrder, Pi.add_apply]
  exact ((height_vector_single (hu.mul ((ha.square.mul hs).sub (hc.mul ht))) i r).add
    (height_vector_single (hv.mul ((ha.square.mul ht).sub (hc.mul hs))) j r)).mono (by omega)

private theorem constant_height {a c s t : ℚ} (ha : Height a H) (hc : Height c H)
    (hs : Height s H) (ht : Height t H) :
    Height (Data.pair a c s t) (14 * H + 3) := by
  exact ((ha.square.mul (hs.square.add ht.square)).sub
    (((height_two.mul hc).mul hs).mul ht)).mono (by omega)

end Block

/-- Inputs to square completion, before any matrix operations. -/
structure Input (D : Data ℚ d m) (T e : QV d) (ε τ : ℚ) (H : ℕ) : Prop where
  widths : Coordinates T H
  centers : Coordinates e H
  damping : Height ε H
  phase : Height τ H
  nodes : Coordinates D.node H
  signs : Coordinates D.sign H

variable {D : Data ℚ d m} {T e : QV d} {ε τ : ℚ}

def elementaryBits (H : ℕ) := 10 * H + 6

theorem Input.scale (h : Input D T e ε τ H) (i : Fin d) :
    Height (D.scale T i) (elementaryBits H) := by
  have hh : Height (if D.upper i then (1 : ℚ) else if D.fine i then 1/2 else 1) 1 := by
    split
    · exact height_one _
    · split
      · exact (height_one 0).div height_two
      · exact height_one _
  exact (hh.div (h.widths i)).mono (by unfold elementaryBits; omega)

private theorem shift (D : Data ℚ d m) (i : Fin d) : Height (D.shift i) H := by
  unfold Data.shift
  split
  · exact height_zero _
  · split
    · exact height_zero _
    · exact (height_one _).neg

theorem Input.angle (h : Input D T e ε τ H) (i : Fin m) :
    Height (D.a i) (elementaryBits H) ∧ Height (D.coupling τ i) (elementaryBits H) := by
  have hn := (h.nodes i).square
  have hd := (height_one 0).add hn
  have ha := (height_two.mul (h.nodes i)).div hd
  have hb := ((height_one 0).sub hn).div hd
  unfold elementaryBits
  exact ⟨ha.mono (by omega),
    (((h.phase.mul (h.signs i)).mul ha).mul hb).mono (by omega)⟩

def formBits (m H : ℕ) := 3 * H + m * (14 * elementaryBits H + 3 + 1) + 1

theorem Input.gram (h : Input D T e ε τ H) :
    Entries (D.gram T ε τ) (formBits m H) := by
  intro i j
  have hd : Height (Matrix.diagonal (fun i => ε / T i ^ 2) i j) (3 * H) := by
    rw [diagonal_apply]
    split
    · exact (h.damping.div (h.widths i).square).mono (by omega)
    · exact height_zero _
  have hb := Height.sum univ (fun l => block_height (h.angle l).1 (h.angle l).2
    (h.scale (D.left l)) (h.scale (D.right l)) (D.left l) (D.right l) i j)
  rw [card_univ, Fintype.card_fin] at hb
  rw [Data.gram, Matrix.add_apply, Matrix.sum_apply]
  exact hd.add hb

theorem Input.linear (h : Input D T e ε τ H) :
    Coordinates (D.linear T τ) (formBits m H) := by
  intro i
  have hb := Height.sum univ (fun l => linear_height (h.angle l).1 (h.angle l).2
    (h.scale (D.left l)) (h.scale (D.right l)) (shift D (D.left l)) (shift D (D.right l))
    (D.left l) (D.right l) i)
  rw [card_univ, Fintype.card_fin] at hb
  rw [Data.linear, Finset.sum_apply]
  exact hb.mono (by unfold formBits; omega)

theorem Input.constant (h : Input D T e ε τ H) :
    Height (D.constant τ) (formBits m H) := by
  have hb := Height.sum univ (fun l => constant_height (h.angle l).1 (h.angle l).2
    (shift D (D.left l)) (shift D (D.right l)))
  rw [card_univ, Fintype.card_fin] at hb
  exact hb.mono (by unfold formBits; omega)

/-- Bound on the inverse-times-linear-vector step. -/
def solveBits (d m H : ℕ) :=
  d * (4 * detBits d (formBits m H) + formBits m H + 1)

/-- Common bound on the five output fields. -/
def completeBits (d m H : ℕ) :=
  4 * detBits d (formBits m H) + formBits m H + H + solveBits d m H +
    d * (formBits m H + solveBits d m H + 1) + 1

structure OutputBits (Q : Output d) (B : ℕ) : Prop where
  matrix : Entries Q.G B
  inverse : Entries Q.inv B
  center : Coordinates Q.β B
  offset : Height Q.δ B
  determinant : Height Q.det B

private theorem compute_eq (D : Data ℚ d m) (T e : QV d) (ε τ : ℚ) :
    D.compute T e ε τ =
      let G := D.gram T ε τ
      let b := D.linear T τ
      let u := G⁻¹ *ᵥ b
      ⟨G, G⁻¹, e - u, D.constant τ - b ⬝ᵥ u, G.det⟩ := by
  have hv (x : QV d) : (Vector.ofFn x).get = x := by funext i; simp
  rw [Data.compute, FastMatrix.tabulate_eq, RationalGeometry.inverse_eq, FastMatrix.det_eq]
  change (⟨_, _, (Vector.ofFn (e - (Vector.ofFn ((D.gram T ε τ)⁻¹ *ᵥ
      (Vector.ofFn (D.linear T τ)).get)).get)).get,
    D.constant τ - (Vector.ofFn (D.linear T τ)).get ⬝ᵥ (Vector.ofFn
      ((D.gram T ε τ)⁻¹ *ᵥ (Vector.ofFn (D.linear T τ)).get)).get, _⟩ : Output d) = _
  simp only [hv]

theorem Input.compute (h : Input D T e ε τ H) :
    OutputBits (D.compute T e ε τ) (completeBits d m H) := by
  have hi : Entries (D.gram T ε τ)⁻¹ (4 * detBits d (formBits m H)) := inverse h.gram
  have hu : Coordinates ((D.gram T ε τ)⁻¹ *ᵥ D.linear T τ) (solveBits d m H) := by
    simpa only [Fintype.card_fin, solveBits] using hi.mulVec h.linear
  rw [compute_eq]
  unfold completeBits
  refine ⟨h.gram.mono (by omega), hi.mono (by omega), ?_, ?_, ?_⟩
  · intro i
    exact ((h.centers i).sub (hu i)).mono (by omega)
  · exact (h.constant.sub (height_dot h.linear hu)).mono (by omega)
  · exact (determinant h.gram).mono (by omega)

end DLog.PairRows
