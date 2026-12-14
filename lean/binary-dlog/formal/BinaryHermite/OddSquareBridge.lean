import BinaryHermite.OddUpper
import BinaryHermite.SquareLift
import BinaryCircle.Matrix

/-!
# Circle solutions and the square-modulus comparison

Once a circle solution supplies values on the odd bundles, only
restrictions to the finite comparison rows remain. The rows are proof
data. The solver uses the original circle matrix.
-/

namespace BinaryHermite.OddHecke

open BinaryHecke Square

variable {n a q d : ℕ}

/-- Assemble the norm inputs from the single square-modulus lift. -/
theorem precision_of_square (s : Square n a q d) {Γ : Type*} [Fintype Γ]
    (hL : 1 < remaining n q)
    (hΓ : IsUnit (Fintype.card Γ : ZMod ((remaining n q)^2))) :
    Precision Γ (remaining n q) q s.lift.u :=
  ⟨hL,s.unit_two,s.unit_q,s.unit_q_sub,hΓ,s.lift.four,s.lift.first,s.lift.second⟩

end BinaryHermite.OddHecke

namespace BinaryCircle.Data

open BinaryHecke BinaryHermite BinaryHermite.Square BinaryHermite.OddHecke

variable {T Γ X I : Type*} [AddCommGroup T] [AddCommGroup Γ] [Fintype X]
  {L n a q d : ℕ}

/-- The comparison property is imposed only on the scalar projection. -/
def Crosses (D : Data T Γ X I (ZMod L)) : Prop :=
  ∀ c p c' p', D.Solves c p → D.Solves c' p' → OddPairing.Cross c c'

variable [Fintype Γ] [DecidableEq Γ] {B E F H O W J : Type*} [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype H] [VAdd T O]

/-- A pointwise upper-modification bridge suffices. The catalog may
identify all twists in the same orbit. The even pairing retains the
actual finite list of rows with their full automorphism weights. -/
theorem crosses_of_upper (D : Data T Γ X I (ZMod (remaining n q))) (s : Square n a q d)
    (hL : 1 < remaining n q)
    (hΓ : IsUnit (Fintype.card Γ : ZMod ((remaining n q)^2)))
    (P : Flags Γ B E H q s.lift.u)
    {ι : J ↪ O} (C : Catalog T F ι) (source : E → W)
    (upper : T → W → Fin (q+1) → O)
    (Hrows : BinaryHermite.OddHecke.Rows P (upperMatrix (remaining n q) C.tag source upper))
    {h : W → ZMod (remaining n q)}
    (hw : ∀ e, h (source e) = Square.reduce (remaining n q) (P.old e))
    (hbridge : ∀ c p, D.Solves c p →
      ∃ v : O → ZMod (remaining n q), (∀ y, y ∉ Set.range ι → v y = 0) ∧
        (∀ (t : T) y, v (t +ᵥ y) = v y) ∧
        ∀ t w, -(∑ i, v (upper t w i)) = c t * h w) :
    D.Crosses := by
  intro c p c' p' hc hc'
  obtain ⟨v,hz,hv,he⟩ := hbridge c p hc
  obtain ⟨v',hz',hv',he'⟩ := hbridge c' p' hc'
  exact Hrows.square_cross (precision_of_square s hL hΓ)
    (C.upper_rows source upper hw hz hv he)
    (C.upper_rows source upper hw hz' hv' he')

end BinaryCircle.Data
