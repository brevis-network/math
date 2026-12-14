import BinaryPT.GeoInput
import BinaryPT.Residues

/-! The character is evaluated in the retained residue ring by binary powers. -/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHermite
open BinaryHermite.Square (remaining)

variable {I : Type} {X : I → Tree}
variable {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)]
  [∀ i, CharP (k i) 2] [∀ i, CharP (J i) 2]
  [∀ i, Fintype (k i)] [∀ i, Fintype (J i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C C₁ : ∀ i, k i} {q d : I → ℕ}
variable {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}
  {hc : ∀ i, C i ≠ 0} {hc₁ : ∀ i, C₁ i ≠ 0}
  {hk : ∀ i, Fintype.card (k i) = q i} {hJ : ∀ i, Fintype.card (J i) = (q i)^2}
  {n a : I → ℕ}

/-- In the inverse residue unit the exponent `d-1` is already part of
the arithmetic formula. No discrete logarithm or lift is used here. -/
theorem PGeometry.character (h : PGeometry X base enc ι D hc hc₁ hk hJ)
    (S : ∀ i, Square (n i) (a i) (q i) (d i))
    (hL : P X (fun i => remaining (n i) (q i))) (ha : P X a) :
    PF X (fun i z =>
      let B := NuImages.choices (base i) (enc i) (ι i) (D i) (hc i) (hc₁ i) (hk i) (hJ i)
      (NuCompute.character (d i) B.images B.marked (z - B.geometry.σ z)
        (S i).residueUnit).val) := by
  let _ : ∀ i, NeZero (remaining (n i) (q i)) := fun i => ⟨(S i).remaining_pos.ne'⟩
  have ht : P X (fun i => (2 : ZMod (remaining (n i) (q i)))) :=
    (hL.znatCast (P.const X 2)).congr fun _ => Nat.cast_two
  have hu : P X (fun i => ((S i).residueUnit⁻¹).val) :=
    hL.zpow (hL.zpow ht ha) (h.input.degree.nsub (P.const X 1))
  intro I' Y σ hs z hz
  apply ((hL.pull hs).zpow (hu.pull hs) (h.classIndex hs hz)).congr
  intro i
  exact (Units.val_pow_eq_pow_val _ _).symm

end BinaryPT
