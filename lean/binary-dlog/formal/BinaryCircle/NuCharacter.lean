import BinaryCircle.Nu
import BinaryHecke.Dihedral

/-!
# The character on the quadratic group

The exponent sign is negative. The choice agrees with the character
used to weight the two circle equations, and rational translations
therefore contribute inverse powers of the base-field cardinality.
-/

namespace BinaryCircle.Nu

open BinaryHecke.Elliptic BinaryHecke.Dihedral

variable {E E₁ F R : Type*} [AddCommGroup E] [AddCommGroup E₁] [Field F] [CommRing R]
  {q d : ℕ} {D : BinaryHecke.Elliptic.Data q d E F} (U : Quotient D E₁)
  (hs : Function.Surjective U.φ) (u : Rˣ)

noncomputable def χ (V : Gamma U.π') : Rˣ := character (u⁻¹) (j U hs V)

theorem χ_trivial (V : T U.π') : χ U hs u (inclT U.π' V)=1 := by
  rw [χ,j_T,character_zero]

theorem χ_frob (V : Gamma U.π') : χ U hs u (frob U.π' V)=χ U hs u V := by
  rw [χ,χ,j_frob]

variable [NeZero d] (hu : u^d=1)

include hu in
theorem χ_add (V W : Gamma U.π') :
    χ U hs u (V+W)=χ U hs u V*χ U hs u W := by
  rw [χ,map_add,character_add (by rw [inv_pow,hu,inv_one] : (u⁻¹)^d=1)]
  rfl

include hu in
theorem χ_marked : χ U hs u (mark U)=(u⁻¹)^2 := by
  rw [χ,j_mark,← Nat.cast_one (R:=ZMod d),← Nat.cast_add]
  exact character_nat (by rw [inv_pow,hu,inv_one]) 2

include hu in
theorem χ_rational (V : G U.π') :
    χ U hs u (inclG U.π' V)=((u^2)⁻¹)^(iota U hs V).val := by
  rw [χ,j_G,character_add (by rw [inv_pow,hu,inv_one] : (u⁻¹)^d=1),
    character,← pow_two,← inv_pow,pow_right_comm]

include hu in
theorem χ_shift (V : Gamma U.π') (h : tr U.π' V=0) :
    ∃ i : ℕ, ν U hs V=i • D.Q ∧ (χ U hs u V).val=((u^2)⁻¹).val^i := by
  let v : G U.π' := kerEquiv U.π' ⟨V,AddMonoidHom.mem_ker.mpr h⟩
  refine ⟨(iota U hs v).val,iota_spec U hs v,?_⟩
  exact congrArg Units.val (χ_rational U hs u hu v)

theorem χ_anti (V : Gamma U.π') (hv : D.π (ν U hs V)= -ν U hs V) : χ U hs u V=1 := by
  rw [χ,j_anti U hs V hv,character_zero]

def twistMap : T D.π →+ T U.π' where
  toFun V := ⟨U.φ V.val,(mem_T _ _).mpr (phi_anti U (anti _ V))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem χ_lift (hπ : Function.Surjective (D.π-AddMonoidHom.id E)) (X : T D.π) :
    ∃ Y : Gamma U.π', ν U hs Y=X.val ∧ tr U.π' Y= -twistMap U X ∧ χ U hs u Y=1 := by
  obtain ⟨Y,hy,ht,hj⟩ := anti_lift U hs hπ X
  exact ⟨Y,hy,Subtype.ext ht,by rw [χ,hj,character_zero]⟩

end BinaryCircle.Nu
