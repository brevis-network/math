import BinarySecant.InteriorGrid

/-!
# The finite pencil and the three geometric charts

The field L permits both the quadratic coordinates and the geometric
ambient coordinates. The e-label of a pair belongs to the base field.
The matrices remain independent of the chosen representatives.
-/

namespace BinarySecant.Dual.Chart

open BinaryCircle Plane

variable {T Γ G I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [AddCommGroup G] [CommRing R] [Field k] [Field K] [Field L]

/-- Coordinate compatibility for the three pencils. -/
structure Grid (D : Data T Γ (Option K) I R) (q : ℕ) (C : Chart Γ L)
    (ρ : K →+* L) (ι : k →+* L) (e : I ≃ Option k) : Prop where
  hb : C.b = D.ι (D.b true)
  hA : C.A = D.A
  hu : ∀ t, C.u t = (D.label true t).map ρ
  hv : ∀ t, C.v t = (frob q (D.label true (D.σ t))).map ρ
  he : ∀ i, C.h (D.pair (D.b true) i).1 = (e i).map ι

namespace Grid

variable {D : Data T Γ (Option K) I R} {q : ℕ} {C : Chart Γ L}
  {ρ : K →+* L} {ι : k →+* L} {e : I ≃ Option k} (B : Grid D q C ρ ι e)

include B in
theorem rational (P : Pencil D) : C.Rational D.ι.range :=
  rational_of_pencil P B.hb B.hA

include B in
theorem right (P : Pencil D) (i : I) :
    C.h (D.pair (D.b true) i).2 = (e i).map ι := by
  rw [← B.he,C.middle]
  exact Or.inr ((add_comm _ _).trans ((P.sum _ _).trans B.hb.symm))

include B in
theorem nonsingular [CharP K 2] [CharP k 2] [CharP L 2]
    (P : Pencil D) (W : Window (D.b true)) (hq : ∃ m : ℕ, q = 2^m)
    (r : Active T) {F : M L →ₗ[L] M L} (H : C.Presents (D.ι r.val) F)
    (hi : Function.Injective F) {x : Option K} (hx : x ∉ Set.range (D.z true))
    (M₀ : M k) (h : ∃ a : L, F (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix M₀) :
    qform M₀ ≠ 0 :=
  grid_nonsingular P W hq B.hb B.hA ρ ι e B.hu B.hv B.he r H hi hx M₀ h

end Grid

end BinarySecant.Dual.Chart
