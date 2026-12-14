import BinarySecant.GeoGrid
import BinarySecant.DualPlane

/-!
# Comparison for the presented bilinear matrices

All shifts are taken in the odd subgroup. The nonzero marked
point belongs to the anti-rational group and cannot coincide
with a rational translate.
-/

namespace BinarySecant.Dual.Chart.Arithmetic

open BinaryCircle BinaryCircle.Plane

variable {T Γ G I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [AddCommGroup G] [CommRing R] [Field k] [Field K] [Field L]
    {D : Data T Γ (Option K) I R} {C : Chart G L} {q : ℕ}
    {ed : Γ →+ G} {σ : G →+ G} {ρ : K →+* L}
    (U : Arithmetic D q C ed σ ρ)

include U

theorem mark_nonzero (P : Pencil D) : C.A + C.A ≠ 0 :=
  fun h => U.distinct P (add_eq_zero_iff_eq_neg.mp h)

theorem mark_not_fixed (P : Pencil D) : σ C.A ≠ C.A := by
  rw [U.anti P]
  exact Ne.symm (U.distinct P)

theorem mark_not_sum (P : Pencil D) (r : Active T) :
    C.A ≠ ed (D.ι r.val) + ed (D.ι r.val) := by
  intro h
  apply U.mark_not_fixed P
  rw [h,map_add,U.fixed_rat]

theorem mark_not_neg_sum (P : Pencil D) (r : Active T) :
    C.A ≠ -(ed (D.ι r.val) + ed (D.ι r.val)) := by
  intro h
  apply U.mark_not_fixed P
  rw [h,map_neg,map_add,U.fixed_rat]

theorem shift_four (W : Window (D.b true)) (r : Active T) :
    4 • ed (D.ι r.val) ≠ 0 := by
  rw [← map_nsmul,← map_nsmul,map_ne_zero_iff _ U.inj,map_ne_zero_iff _ D.inj]
  exact W.four_ne r

variable [Fintype K] [CharP L 2]

/-- Convert the geometric tests at all parameters to coincidence on
the original finite grid. Independent nonzero rescalings are allowed. -/
theorem coincidence (P : Pencil D) (W : Window (D.b true))
    (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2) (ι : k →+* L)
    {r s : Active T} (hr : r ≠ s) (hs : r ≠ -s)
    {x y : Option K} {F J : M L →ₗ[L] M L} {A B : Raw k}
    (hf : C.Presents (ed (D.ι r.val)) F) (hg : C.Presents (ed (D.ι s.val)) J)
    (sf : Function.Surjective F) (sg : Function.Surjective J)
    (hx : similar (raw (F (point (x.map ρ) ((frob q x).map ρ)))) (A.map ι))
    (hy : similar (raw (J (point (y.map ρ) ((frob q y).map ρ)))) (B.map ι))
    (ha : singular A ≠ 0) (hb : singular B ≠ 0) :
    similar A B ↔ ∃! t, x = contact D s t ∧ y = contact D r t :=
  U.coincidence_of_eval P W hq hK ι hr hs (x:=x) (y:=y) hx hy
    (hf.detects sf (U.mark_nonzero P) (U.mark_not_sum P r) (U.mark_not_neg_sum P r)
      (U.shift_four W r) _ _)
    (hg.detects sg (U.mark_nonzero P) (U.mark_not_sum P s) (U.mark_not_neg_sum P s)
      (U.shift_four W s) _ _) ha hb

end BinarySecant.Dual.Chart.Arithmetic

