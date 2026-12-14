import BinarySecant.GeoChart
import BinarySecant.Direction
import BinarySecant.ChartRestrict
import BinarySecant.Quadric

/-!
# The geometric comparison on the arithmetic grid

The middle pencil yields a bijective labelling of the grid over k.
The matrices are allowed independent projective representatives over k.
-/

namespace BinarySecant.Dual.Chart.Arithmetic

open BinaryCircle BinaryCircle.Plane

variable {T Γ G I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [AddCommGroup G] [CommRing R] [Field k] [Field K] [Field L]
    {D : Data T Γ (Option K) I R} {C : Chart G L} {q : ℕ}
    {ed : Γ →+ G} {σ : G →+ G} {ρ : K →+* L}
    (U : Arithmetic D q C ed σ ρ)

include U

/-- Compatibility with a specified finite enumeration of the rational pencil. -/
theorem grid_of_labels (ι : k →+* L) (e : I ≃ Option k)
    (he : ∀ i, C.h (ed (D.pair (D.b true) i).1) = (e i).map ι) :
    Grid D q (C.restrict ed U.inj U.hb U.hA) ρ ι e :=
  Grid.of_restrict U.inj U.hb U.hA U.hu U.hv he

/-- Restriction to the finite group preserves all three projection labels. -/
theorem grid [Algebra k L] [Fintype k] (W : Direction D k G L ed σ) (hw : C.h = W.ν) :
    Grid D q (C.restrict ed U.inj U.hb U.hA) ρ (algebraMap k L) W.e :=
  U.grid_of_labels _ _ (fun i => by rw [hw]; exact (W.pair i).1)

variable [Fintype K] [CharP L 2]

theorem contact_inj (P : Pencil D) (W : Window (D.b true))
    (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2) (r : Active T) :
    Function.Injective (contact D r) :=
  (U.realization P hq hK).injective W r

/-- After testing the two rulings at a point, one is left with the
unscaled criterion needed for the comparison theorem. -/
theorem detects_of_eval (P : Pencil D) (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2)
    (ι : k →+* L) {r : Active T} {x : Option K} {F : Raw k} {M₀ : Raw L}
    (he : similar M₀ (F.map ι))
    (hf : ∀ t, M₀.eval (C.h t) (C.h (t-C.A)) = 0 ↔
      C.u (t-ed (D.ι r.val)) = x.map ρ ∨ C.v (C.b-t-ed (D.ι r.val)) = (frob q x).map ρ) :
    (C.pencil σ (U.sigma_inj P hq) U.fixed_b (U.anti P)).Detects C.h
      ((U.realization P hq hK).rat r.val) (x.map ρ) (F.map ι) :=
  (U.detects P hq hK (U.fixed_rat r.val) hf).of_similar he

theorem coincidence_of_eval (P : Pencil D) (W : Window (D.b true))
    (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2)
    (ι : k →+* L) {r s : Active T} (hdiff : r ≠ s) (hsum : r ≠ -s)
    {x y : Option K} {F M₀ : Raw k} {X Y : Raw L}
    (hex : similar X (F.map ι)) (hey : similar Y (M₀.map ι))
    (hx : ∀ t, X.eval (C.h t) (C.h (t-C.A)) = 0 ↔
      C.u (t-ed (D.ι r.val)) = x.map ρ ∨ C.v (C.b-t-ed (D.ι r.val)) = (frob q x).map ρ)
    (hy : ∀ t, Y.eval (C.h t) (C.h (t-C.A)) = 0 ↔
      C.u (t-ed (D.ι s.val)) = y.map ρ ∨ C.v (C.b-t-ed (D.ι s.val)) = (frob q y).map ρ)
    (hF : singular F ≠ 0) (hM : singular M₀ ≠ 0) :
    similar F M₀ ↔ ∃! t, x = contact D s t ∧ y = contact D r t :=
  (U.realization P hq hK).coincidence W ι C.middle hdiff hsum
    (U.detects_of_eval P hq hK ι (r:=r) (x:=x) hex hx)
    (U.detects_of_eval P hq hK ι (r:=s) (x:=y) hey hy) hF hM

end BinarySecant.Dual.Chart.Arithmetic

