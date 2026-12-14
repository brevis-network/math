import BinarySecant.Columns
import BinarySecant.DualGrid
import BinarySecant.GeoGrid
import BinarySecant.GeoPresented
import BinarySecant.GeoDirection
import BinarySecant.PlaneRowFinite
import BinarySecant.Quadric

/-!
# Realizing all incidence identities on one rational grid

The same normalized matrix is used for testing membership of a plane,
for both mixed identities and for recognizing coincident projectivities.
The finite direction enumeration is common to every active shift.
-/

namespace BinarySecant

open BinaryCircle BinaryCircle.Plane BinaryCircle.Weight BinarySecant.Dual

variable {T Γ G I R k K L : Type*}
    [AddCommGroup T] [AddCommGroup Γ] [AddCommGroup G] [CommRing R]
    [Field k] [Field K] [Field L] [Fintype k] [Fintype K]
    [DecidableEq Γ] [DecidableEq K] [CharP L 2] [IsAlgClosed L]
    {D : Data T Γ (Option K) I R} {q : ℕ} {C : Dual.Chart G L}
    {ed : Γ →+ G} {σ φ : G →+ G} {ρ : K →+* L} {ι : k →+* L}
    {e : I ≃ Option k} {V : Covers Γ K}

namespace Dual.Chart.Arithmetic

theorem quadric (U : Arithmetic D q C ed σ ρ)
    (B : Grid D q (C.restrict ed U.inj U.hb U.hA) ρ ι e)
    (cfg : Tensor.Config C) (P : Pencil D) (W : Window (D.b true))
    (S : Tangent.Section D q V) (hA : D.A + D.A ∉ D.ι.range)
    (hq : ∃ m : ℕ, q = 2^m) (hk : Fintype.card k = q) (hK : Fintype.card K = q^2) :
    Nonempty (Quadric P V q k) := by
  let _ : CharP k 2 := ι.charP ι.injective 2
  let _ : CharP K 2 := ρ.charP ρ.injective 2
  obtain ⟨X⟩ := U.finite_columns B cfg P W hq hk hK
  have hm := B.compare (F := fun r => (X.F r).toLinearMap)
    (A := fun r x => raw (X.M₀ r x)) P W hA (X.restricted U) X.similar
  refine ⟨⟨e,fun r x => raw (X.M₀ r x),?_,X.invertible,U.contact_inj P W hq hK,
    hm.1,hm.2,?_⟩⟩
  · intro r x a
    exact B.ground_zero P W S r (X.restricted U r) (X.F r).injective x (X.M₀ r x) (X.lift r x) a
  · intro r s hrs hsum x y hx hy
    exact U.coincidence P W hq hK ι hrs hsum (X.presents r) (X.presents s)
      (X.F r).surjective (X.F s).surjective (X.similar r x) (X.similar s y)
      (X.invertible r x hx) (X.invertible s y hy)

end Dual.Chart.Arithmetic

/-- Specialization when the middle pencil is given by its actual
rational directions and the other two come from the double cover. -/
theorem Direction.quadric [Algebra k L] (d₀ : Direction D k G L ed (-φ))
    (B : DoubleCover D ed φ L q)
    (U : Dual.Chart.Arithmetic D q (d₀.chart B) ed (-φ) ρ)
    (cfg : Tensor.Config (d₀.chart B)) (P : Pencil D) (W : Window (D.b true))
    (S : Tangent.Section D q V) (hA : D.A + D.A ∉ D.ι.range)
    (hq : ∃ m : ℕ, q = 2^m) (hk : Fintype.card k = q) (hK : Fintype.card K = q^2) :
    Nonempty (Quadric P V q k) :=
  U.quadric (U.grid d₀ rfl) cfg P W S hA hq hk hK

end BinarySecant
