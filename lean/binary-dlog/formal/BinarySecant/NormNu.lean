import BinarySecant.NormPencil
import BinaryCircle.NuDescent

/-!
# An explicit lifted character for the quotient presentation

For a circle grid built from ν, use the exact same exponent j on the
quadratic point group, replacing only the scalar by its Newton lift.
The resulting grid norm has the required precision independently of
any search for a character.
-/

noncomputable section
namespace BinarySecant.Norm

open BinaryCircle BinaryCircle.Nu BinaryHermite BinaryHermite.Square
open BinaryHecke.Elliptic BinaryHecke.Dihedral BinaryHecke.Old

variable {E E₁ F X I : Type*} [AddCommGroup E] [AddCommGroup E₁] [Field F]
  {n a q d : ℕ} {D : BinaryHecke.Elliptic.Data q d E F}
  (s : Square n a q d) (U : Quotient D E₁) (hs : Function.Surjective U.φ)
  (u : (ZMod (remaining n q))ˣ) (hu : u.val = (2:ZMod (remaining n q))^a)
  (b : Bool → T U.π') (label : Bool → Gamma U.π' → X)
  (pair : T U.π' → I → Gamma U.π' × Gamma U.π')
  (mult : Bool → T U.π' → I → I → X → ℕ)
  (P : Pencil (circleData U hs u b label pair mult))

/-- The field construction provides the lifted character by evaluation
on the same finite labels. -/
def nu_lifted : Raised s P where
  χ t := Nu.χ U hs s.lift.u t.val
  red t := by
    let f := (reduce (remaining n q)).toMonoidHom
    have e : Units.map f s.lift.u = u := Units.ext (s.lift_reduce.trans hu.symm)
    change (Units.map f (Nu.χ U hs s.lift.u t.val)).val = (Nu.χ U hs u t.val).val
    rw [Nu.χ, Nu.χ, character, character, map_pow, map_inv, e]
  inverse t := by
    let _ : NeZero d := ⟨s.N_pos.ne'⟩
    change Nu.χ U hs s.lift.u (sigma U.π' t.val) = (Nu.χ U hs s.lift.u t.val)⁻¹
    apply eq_inv_of_mul_eq_one_right
    rw [← χ_add U hs s.lift.u s.lift.period]
    have e : inclT U.π' (tr U.π' t.val) = t.val + sigma U.π' t.val :=
      (geometry U.π').tr_spec _
    rw [← e, χ_trivial]
  shift t := by
    let _ : NeZero d := ⟨s.N_pos.ne'⟩
    change Nu.χ U hs s.lift.u (t.val-mark U) = Nu.χ U hs s.lift.u t.val * s.lift.u^2
    have e := χ_add U hs s.lift.u s.lift.period (t.val-mark U) (mark U)
    rw [sub_add_cancel, χ_marked U hs s.lift.u s.lift.period, inv_pow] at e
    rw [e, mul_assoc, inv_mul_cancel, mul_one]

end BinarySecant.Norm

