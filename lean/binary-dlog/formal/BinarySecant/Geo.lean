import BinarySecant.GeoDescent
import BinarySecant.PencilBasic
import BinarySecant.Active

/-!
# Reversed special pairs on the actual finite row labels

The quadratic point group embeds in the geometric group as the fixed
points of the square of the twist Frobenius. This identifies the
geometric norm fibre with the actual finite trace fibre. All geometric
labels below are evaluated through the original finite lookup map.
-/

namespace BinarySecant.Geo

open BinaryCircle BinaryCircle.Plane

variable {T Γ X I R G Y : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [AddCommGroup G]

/-- Compatibility of the two presentations. The last condition is a
point in a quadratic fibre together with Frobenius stability of that
fibre. It suffices to take a geometric group containing all points of
degree dividing four. -/
structure Realization (D : Data T Γ X I R) (B : Pencil G Y) where
  ed : Γ →+ G
  inj : Function.Injective ed
  comm : ∀ t, ed (D.σ t) = B.σ (ed t)
  centre : ed (D.ι (D.b true)) = B.b
  fixed : ∀ t, B.σ (B.σ t) = t → ∃ u, ed u = t
  label : X → Y
  label_inj : Function.Injective label
  read : ∀ t, label (D.label true t) = B.f (ed t)
  rational : ∀ x, B.Rational (label x)

namespace Realization

variable {D : Data T Γ X I R} {B : Pencil G Y} (U : Realization D B)

/-- The image of the rational point group. -/
def rat : T →+ G := U.ed.comp D.ι

theorem rat_inj : Function.Injective U.rat := U.inj.comp D.inj

theorem stable (t : T) : B.σ (U.rat t) = U.rat t := by
  rw [rat,AddMonoidHom.comp_apply,← U.comm,BinarySecant.Pencil.fixed]

theorem norm_iff (t : Γ) : B.norm (U.ed t) ↔ D.tr t = D.b true := by
  rw [Pencil.norm,← U.comm,← map_add,← D.tr_spec,← U.centre,U.inj.eq_iff,D.inj.eq_iff]

theorem lift_trace (t : G) (ht : B.norm t) : ∃ u : Trace D, U.ed u.val = t := by
  obtain ⟨u,rfl⟩ := U.fixed _ (Pencil.norm_stable ht)
  exact ⟨⟨u,(U.norm_iff u).mp ht⟩,rfl⟩

include U in
theorem norm_not_double (H : Window (D.b true)) (t : G) (ht : B.norm t) :
    t+t ≠ B.b := by
  intro he
  obtain ⟨u,rfl⟩ := U.lift_trace _ ht
  have hσ : D.σ u.val = u.val := U.inj
    ((U.comm u.val).trans (add_left_cancel (ht.trans he.symm)))
  obtain ⟨w,hw⟩ := (D.fixed _).mp hσ
  apply H.not_double w
  rw [two_nsmul,← BinarySecant.Pencil.tr_base D w,hw,u.property]

theorem four_ne (H : Window (D.b true)) (r : Active T) :
    4 • U.rat r.val ≠ 0 := by
  rw [← map_nsmul]
  exact fun he => H.four_ne r (U.rat_inj (he.trans (map_zero _).symm))

theorem diff_ne (H : Window (D.b true)) (r s : Active T) (h : r ≠ s) :
    2 • (U.rat r.val - U.rat s.val) ≠ 0 := by
  rw [← map_sub,← map_nsmul]
  exact fun he => H.two_sub_ne r s h (U.rat_inj (he.trans (map_zero _).symm))

theorem sum_ne (H : Window (D.b true)) (r s : Active T) (h : r ≠ -s) :
    2 • (U.rat r.val + U.rat s.val) ≠ 0 := by
  rw [← map_add,← map_nsmul]
  exact fun he => H.two_add_ne r s h (U.rat_inj (he.trans (map_zero _).symm))

theorem read_special (r : Active T) (u : Trace D) :
    U.label (D.label true (u.val-D.ι r.val)) = B.f (U.ed u.val-U.rat r.val) := by
  rw [U.read,map_sub]
  rfl

include U in
theorem injective (H : Window (D.b true)) (r : Active T) :
    Function.Injective (fun t : Trace D => D.label true (t.val-D.ι r.val)) := by
  intro t w h
  have he := congrArg U.label h
  rw [U.read_special,U.read_special] at he
  exact Subtype.ext (U.inj (Pencil.point_inj (U.stable _) (U.four_ne H r)
    ((U.norm_iff _).mpr t.property) ((U.norm_iff _).mpr w.property) he))

include U in
theorem trace_iff (H : Window (D.b true)) (r s : Active T) (x y : X) :
    (∃! t, B.norm t ∧ U.label x = B.f (t-U.rat s.val) ∧ U.label y = B.f (t-U.rat r.val)) ↔
      ∃! u : Trace D, x = D.label true (u.val-D.ι s.val) ∧
        y = D.label true (u.val-D.ι r.val) := by
  constructor
  · rintro ⟨t,⟨ht,hx,hy⟩,_⟩
    obtain ⟨u,rfl⟩ := U.lift_trace _ ht
    have hx' := U.label_inj (hx.trans (U.read_special s u).symm)
    have hy' := U.label_inj (hy.trans (U.read_special r u).symm)
    exact ⟨u,⟨hx',hy'⟩,fun z hz => U.injective H s (hz.1.symm.trans hx')⟩
  · rintro ⟨u,⟨hx,hy⟩,_⟩
    have ht := (U.norm_iff _).mpr u.property
    have hx' := (congrArg U.label hx).trans (U.read_special s u)
    have hy' := (congrArg U.label hy).trans (U.read_special r u)
    exact ⟨_,⟨ht,hx',hy'⟩,fun z hz => Pencil.point_inj (U.stable _) (U.four_ne H s)
      hz.1 ht (hz.2.1.symm.trans hx')⟩

variable {k L : Type*} [Field k] [Field L] [CharP L 2]

/-- The exact input required for the two interior columns of the mixed
weighted matrix product.  The scalar comparison is over k, even though
the three directions used in its proof may be over a larger field. -/
theorem coincidence (H : Window (D.b true)) (ι : k →+* L)
    {v : G → Option L} (hv : ∀ a b, v a = v b ↔ a = b ∨ a+b = B.b)
    {r s : Active T} (hdiff : r ≠ s) (hsum : r ≠ -s)
    {x y : X} {F M : Raw k}
    (hf : B.Detects v (U.rat r.val) (U.label x) (F.map ι))
    (hg : B.Detects v (U.rat s.val) (U.label y) (M.map ι))
    (hF : singular F ≠ 0) (hM : singular M ≠ 0) :
    similar F M ↔ ∃! u : Trace D, x = D.label true (u.val-D.ι s.val) ∧
      y = D.label true (u.val-D.ι r.val) :=
  (Pencil.coincidence_map ι (U.stable _) (U.stable _) (U.four_ne H r) (U.four_ne H s)
    (U.diff_ne H r s hdiff) (U.sum_ne H r s hsum) (U.rational x) (U.rational y)
    hv (U.norm_not_double H) hf hg hF hM).trans (U.trace_iff H r s x y)

end Realization
end BinarySecant.Geo

