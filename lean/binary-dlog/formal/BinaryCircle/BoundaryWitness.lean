import BinaryCircle.SpecialDirections
import BinaryCircle.BoundaryPresentation
import BinaryCircle.PlaneDual

/-!
# Row witnesses without prescribed multiplicities

Ordinary rows use the jet realization and the two Hom arrows.
Exceptional rows use one or two distinguished directions or the
translation maps at the two places. The only connection to the
computed multiplicities is the formula defining the cofactor plane.
-/

namespace BinaryCircle.Modifications

open Boundary

variable {T Γ I R E O k K : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddAction T E] [AddAction T O] {q : ℕ} [Field k] [Field K] [DecidableEq K]
  [DecidableEq Γ] (M : Modifications q T (Option K) E O)
  (D : Data T Γ (Option K) I R) (ι : k →+* K) (m m' : E → Γ → ℕ)

/-- The pointwise alternative for one even source at one place. -/
def DirectionRow (U : Plane.Covers Γ K) (j : Bool) (a : T) (x : E) : Prop :=
  (∃ A B : Option (Semistable T Γ),
    Realizes D (D.b j-a) (m x) A ∧ Realizes D (D.b j+a) (moved D a (m' x)) B ∧
    SpecialMaps k D j a (fun i => M.shape j (M.upper a x i)) A B) ∨
  Nonempty (M.ArrowPlane D ι m m' j a x U)

variable {M D ι m m'} [Fintype k] [Fintype K] [CharP K 2]

/-- All eight exceptional rows and the general row directly produce
the geometric input of the incidence construction. -/
theorem PlaneData.of_directions (U : Bool → Plane.Covers Γ K)
    (power : ∃ i : ℕ, q=2^i) (base : Fintype.card k=q) (extension : Fintype.card K=q^2)
    (representatives : ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = D.b j)
    (twist : ∀ t x y, m (t +ᵥ x) (y+D.ι t) = m x y)
    (twist' : ∀ t x y, m' (t +ᵥ x) (y+D.ι t) = m' x y)
    (hf : D.FactorIndex)
    (computed : ∀ j a i i',
      let p := D.pair (D.b j-a) i
      let p' := D.pair (D.b j+a) i'
      D.mult j a i i' = ((U j).through p.1 p.2 p'.1).mult q)
    (rows : ∀ j a x, M.detEven x + a = D.b j → M.DirectionRow D ι m m' (U j) j a x) :
    M.PlaneData D ι m m' := by
  refine ⟨power,base,extension,representatives,twist,twist',?_⟩
  intro j a x hx
  rcases rows j a x hx with ⟨A,B,hA,hB,hS⟩|⟨h⟩
  · exact Or.inl ⟨A,B,hA,hB,hS.special⟩
  · obtain ⟨A⟩ := h
    exact Or.inr ⟨A.toGeneral hf (computed j a)⟩

end BinaryCircle.Modifications
