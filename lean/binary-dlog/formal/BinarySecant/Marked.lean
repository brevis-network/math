import BinarySecant.Basic
import BinaryHermite.SquareLift

/-! # The marked point has no rational double -/

namespace BinarySecant

open BinaryCircle BinaryHermite BinaryHermite.Square

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {n a q d : ℕ}

theorem marked_ne {D : Data T Γ X I R} {u : Rˣ} (H : D.Valid q u)
    (hne : (q:R)^2≠1) : D.A+D.A ∉ D.ι.range := by
  rintro ⟨w,hw⟩
  have he := H.trivial w
  rw [hw,H.add,H.marked,← sq,inv_pow,inv_pow,inv_eq_one] at he
  apply hne
  rw [← H.square,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,he]
  rfl

theorem marked (S : Square n a q d) (hL : 1 < remaining n q)
    {D : Data T Γ X I (ZMod (remaining n q))} {u} (H : D.Valid q u) :
    D.A+D.A ∉ D.ι.range := by
  let _ : Fact (1 < remaining n q) := ⟨hL⟩
  let _ : Nontrivial (ZMod (remaining n q)) := ZMod.nontrivial_iff.mpr hL.ne'
  apply marked_ne H
  have he := (S.unit_q_add.mul S.unit_q_sub).map (reduce (remaining n q))
  rw [map_mul,map_sub,map_add,map_natCast,map_one,← sq_sub_sq,one_pow] at he
  exact sub_ne_zero.mp he.ne_zero

end BinarySecant
