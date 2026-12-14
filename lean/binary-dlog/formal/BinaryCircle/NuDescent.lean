import BinaryCircle.NuCharacter
import BinaryCircle.True

/-!
# The circle character and descent data for the quotient

The unresolved geometric data in this file are the two representative
choices, the double-cover labels, the lists of degree-two divisors and
their multiplicities. The validity proof asks for the label-fibre
identity and the sums of the listed pairs. The group conditions are
constructed here.
-/

namespace BinaryCircle.Nu

open BinaryHecke.Elliptic

variable {E E₁ F R X I : Type*} [AddCommGroup E] [AddCommGroup E₁] [Field F] [CommRing R]
  {q d : ℕ} {D : BinaryHecke.Elliptic.Data q d E F} (U : Quotient D E₁)
  (hs : Function.Surjective U.φ) (u : Rˣ)
  (b : Bool → T U.π') (label : Bool → Gamma U.π' → X)
  (pair : T U.π' → I → Gamma U.π' × Gamma U.π')
  (mult : Bool → T U.π' → I → I → X → ℕ)

noncomputable def circleData : BinaryCircle.Data (T U.π') (Gamma U.π') X I R where
  toGeometry := geometry U.π'
  A := mark U
  b := b
  χ := χ U hs u
  label := label
  pair := pair
  mult := mult

variable [NeZero d] (hu : u^d=1)

include hu in
theorem valid (hsq : u.val^2=(q:R))
    (hl : ∀ i t w, label i t=label i w ↔ w=t ∨ w=inclT U.π' (b i)+mark U-t)
    (hp : ∀ a i, (pair a i).1+(pair a i).2=inclT U.π' a) :
    (circleData U hs u b label pair mult).Valid q u where
  square := hsq
  anti := mark_anti U
  distinct := mark_distinct U
  add := χ_add U hs u hu
  trivial := χ_trivial U hs u
  marked := χ_marked U hs u hu
  labels := hl
  sum := hp

variable (ht : Function.Surjective (tr U.π'))

noncomputable def descent :
    BinaryCircle.Weight.Descent (circleData U hs u b label pair mult)
      U.π' (ν U hs) D.Q (u^2) where
  emb := (Gamma U.π').subtype
  frob := fun t => by
    change U.π' t.val = -(sigma U.π' t).val
    rw [sigma_val,neg_neg]
  onto := ht
  marked := ν_marked U hs
  shift := χ_shift U hs u hu

theorem descent_lift (hπ : Function.Surjective (D.π-AddMonoidHom.id E))
    (X₀ : T D.π) :
    ∃ t, ν U hs ((descent U hs u b label pair mult hu ht).emb t)=X₀.val ∧
      (circleData U hs u b label pair mult).tr t= -twistMap U X₀ ∧
      (circleData U hs u b label pair mult).χ t=1 :=
  χ_lift U hs u hπ X₀

end BinaryCircle.Nu
