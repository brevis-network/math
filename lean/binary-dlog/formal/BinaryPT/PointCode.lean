import BinaryPT.Container
import BinaryHecke.Model

/-!
# Encoding ordinary elliptic curve points

The tree stores an optional pair of field elements. Neither the coefficients
of the curve nor the proof of nonsingularity are part of the point code.
-/

namespace BinaryPT

open WeierstrassCurve BinaryHecke.Model

section Code

variable {F : Type} [Field F] {W : Affine F}

/-- The absent pair represents the point at infinity. -/
def pointCode : W.Point → Option (F × F)
  | .zero => none
  | .some z w _ => some (z, w)

theorem pointCode_injective : Function.Injective (pointCode (W := W)) := by
  intro p q
  cases p <;> cases q <;> simp [pointCode]

instance [Pack F] : Pack W.Point := ⟨fun p => encode (pointCode p)⟩

instance [Pack F] [FaithfulPack F] : FaithfulPack W.Point :=
  ⟨(encode_injective (A := Option (F × F))).comp (pointCode_injective (W := W))⟩

@[simp] theorem encode_point_zero [Pack F] : encode (0 : W.Point) = .num 0 := rfl

@[simp] theorem encode_point_some [Pack F] {z w : F} (h : W.Nonsingular z w) :
    encode (Affine.Point.some z w h) = encode (some (z, w)) := rfl

end Code

variable {I : Type} {X : I → Tree}
  {k K : I → Type} [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Algebra (k i) (K i)]
  [∀ i, Pack (K i)] {A c : ∀ i, k i} {p : ∀ i, Point (K i) (A i) (c i)}

theorem P.pointCode (hp : P X p) : P X (fun i => BinaryPT.pointCode (p i)) := hp

theorem P.of_pointCode (hp : P X (fun i => BinaryPT.pointCode (p i))) : P X p := hp

theorem P.zeroPoint (X : I → Tree) (K : I → Type) [∀ i, Field (K i)]
    [∀ i, Algebra (k i) (K i)] [∀ i, Pack (K i)] (A c : ∀ i, k i) :
    P X (fun i => (0 : Point (K i) (A i) (c i))) :=
  P.const X (Tree.num 0)

theorem Bounded.point (hK : Bounded X K) (A c : ∀ i, k i) :
    Bounded X (fun i => Point (K i) (A i) (c i)) := by
  obtain ⟨d, hd⟩ := (hK.prod hK).option
  exact ⟨d, fun i q => hd i (pointCode q)⟩

end BinaryPT
