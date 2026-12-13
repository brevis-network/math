import DLog.RationalSum
import DLog.RationalCoordinates
import DLog.RationalFrameCenters

/-!
# Executing the retained sums from rational data and integer basis changes

The evaluator reads the split dimensions, a coordinate ordering and an
integer matrix for each active product. The orthogonal rotation and reduction
trace occur only in the proof of agreement with the mathematical frame.
-/

namespace DLog.RationalFrameSum

open Matrix Finset DLog.Precision
open DLog.RationalGeometry (QCols QMat QV)
open DLog.RationalInput (value)

variable {m n J : ℕ}

/-- Finite information extracted from a frame, with no real entries. -/
structure Change (m n : ℕ) where
  k : ℕ
  l : ℕ
  order : Fin (k + l) ≃ Fin m ⊕ Fin n
  M : Matrix (Fin (k + l)) (Fin (k + l)) ℤ

def ofFrame {A : Matrix (Fin m) (Fin n) ℝ} {W : Fin (m + n) → ℝ}
    (H : Frame A W) : Change m n :=
  ⟨H.k, H.l, H.order, H.M⟩

/-- Build the rational center, squared lengths and local factors for one product. -/
def input (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J) (C : Change m n) :
    RationalSum.Input :=
  let W := RationalProducts.width L p
  let a := RationalProducts.center b z L p
  let F : QMat (C.k + C.l) :=
    (RationalProducts.basis A W).submatrix C.order C.order * C.M.map (Int.castRingHom ℚ)
  let t := RationalProducts.shift c W a ∘ C.order
  let ξ := RationalProducts.frequency m n W a ∘ C.order
  { center := RationalCenters.center C.k C.l F t ξ
    sq := RationalCenters.axisSq C.k C.l F
    coefficient := (RationalProducts.prefactor m n b L p, 0)
    gram := RationalGeometry.gram C.k C.l F
    energy := fun xs => RationalGeometry.energy C.k C.l F t ξ (RationalSum.unpack C.k C.l xs)
    angle := fun xs => RationalGeometry.angle C.k C.l F t ξ (RationalSum.unpack C.k C.l xs) }

/-- Enumerate the sparse products and the rational closed balls and return
the common-denominator pair after pointwise downward rounding. -/
def evaluate (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (C : Box.ProductIndex (m + n) J → Change m n) : ℚ × ℚ :=
  RationalSum.traverse (RationalProducts.products b J L)
    (fun p => (input b z L A c p (C p)).toProduct) (bits b (m + n))

section Point

variable (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
  (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
  (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p))

theorem input_matches :
    (input b z L A c p (ofFrame H)).Matches (Box.coeff b p) (RationalFrame.data b z L A c p H) := by
  refine ⟨RationalFrame.axisSq_pos A L p H, RationalFrame.axisSq_eq b z L A c p H,
    RationalFrame.center_eq b z L A c p H, ?_⟩
  have hq (q : ℚ) : value (q, 0) = (q : ℂ) := by apply Complex.ext <;> simp [value]
  change value (RationalProducts.prefactor m n b L p, 0) = _
  rw [hq, RationalProducts.cast_prefactor]
  rfl

/-- In particular, the scalar and the analytic frame use the same suffix
and dual-prefix vectors in both the energy and the phase. -/
theorem unpack_data (q : (RationalFrame.data b z L A c p H).Point) :
    RationalSum.unpack H.k H.l (RationalSum.coords (RationalFrame.data b z L A c p H) q) =
      H.coeffEquiv q :=
  RationalSum.unpack_coordinates H.k H.l H.triangular q

theorem update_eq (ℓ : ℕ) :
    (input b z L A c p (ofFrame H)).update (RationalFrame.data b z L A c p H) ℓ =
      RationalFrame.update b z L A c p H ℓ := by
  let Z := RationalFrame.data b z L A c p H
  let I := input b z L A c p (ofFrame H)
  let F := RationalFrame.basis A L p H
  let t := RationalFrame.shift b z L c p H
  let ξ := RationalFrame.frequency b z L p H
  have he : (fun q : Z.Point => I.energy (RationalSum.coords Z q)) =
      (fun q => RationalGeometry.energy H.k H.l F t ξ (H.coeffEquiv q)) :=
    funext fun q => congrArg (RationalGeometry.energy H.k H.l F t ξ) (unpack_data b z L A c p H q)
  have ha : (fun q : Z.Point => I.angle (RationalSum.coords Z q)) =
      (fun q => RationalGeometry.angle H.k H.l F t ξ (H.coeffEquiv q)) :=
    funext fun q => congrArg (RationalGeometry.angle H.k H.l F t ξ) (unpack_data b z L A c p H q)
  rw [RationalSum.Input.update, he, ha]
  rfl

end Point

private theorem evaluate_attach {ι : Type*} (s : Finset ι) (P : ι → RationalSum.Product) (ℓ : ℕ) :
    RationalSum.evaluate s.attach (fun i => P i.val) ℓ = RationalSum.evaluate s P ℓ := by
  have h : RationalSum.numerators s.attach (fun i => P i.val) ℓ =
      RationalSum.numerators s P ℓ := by
    rw [RationalSum.numerators, RationalSum.numerators, RationalSum.indices, RationalSum.indices,
      sum_sigma, sum_sigma]
    exact sum_attach s (fun i => ∑ z ∈ (P i).leaves ℓ, ((P i).scalar z).evaluate ℓ)
  exact congrArg (fun v : ℤ × ℤ =>
    ((v.1 : ℚ) / 2 ^ (110 * ℓ), (v.2 : ℚ) / 2 ^ (110 * ℓ))) h

/-- Agreement of the full rational computation with the transformed
expansion. Only the changes at active products have to match. -/
theorem evaluate_eq (b J : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (C : Box.ProductIndex (m + n) J → Change m n)
    (H : ∀ p : Active b J L, Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p.val))
    (hC : ∀ p : Active b J L, C p.val = ofFrame (H p)) :
    value (evaluate b J z L A c C) = RationalFrame.output b J z L A c H := by
  let ℓ := bits b (m + n)
  let I := fun p : Active b J L => input b z L A c p.val (C p.val)
  let Z := fun p : Active b J L => RationalFrame.data b z L A c p.val (H p)
  have hm : ∀ p ∈ (Box.products b J L).attach, (I p).Matches (Box.coeff b p.val) (Z p) := by
    intro p _
    unfold I
    rw [hC p]
    exact input_matches b z L A c p.val (H p)
  have hu : (fun p => (I p).update (Z p) ℓ) =
      (fun p => RationalFrame.update b z L A c p.val (H p) ℓ) := by
    funext p
    unfold I
    rw [hC p]
    exact update_eq b z L A c p.val (H p) ℓ
  have hR : radius b (m + n) ^ 2 = 64 * (ℓ : ℝ) := Real.sq_sqrt (by positivity)
  have he := RationalSum.evaluate_inputs_eq (I := I) (Z := Z)
    (w := fun p => Box.coeff b p.val) hR hm
  rw [evaluate, RationalSum.traverse_eq, RationalProducts.products_eq, ← evaluate_attach]
  exact he.trans (congrArg (fun Y : Active b J L → LatticeData (m + n) =>
    (latticeExpansion (Box.products b J L).attach (fun p => Box.coeff b p.val) Y
      (radius b (m + n))).output ℓ) hu)

end DLog.RationalFrameSum
