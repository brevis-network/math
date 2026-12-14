import BinarySecant.TangentPlan
import BinaryCircle.JetBounds

/-!
# Exact support of the computed plane on the finite quartic

Transport the absence of a fifth zero from the translated model through
the label equivalence. This argument needs the marked half only over the
quadratic field, including when it is not rational over the base field.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite Plane

namespace Plane.Covers

variable {G H K : Type*} [Field K] [DecidableEq G] [DecidableEq H]

theorem relabel_exact {U : Covers G K} (h : U.FullSupport) (e : G ≃ H) :
    (U.relabel e).FullSupport := by
  intro x y z w B hn hv t ht
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨z,rfl⟩ := e.surjective z
  obtain ⟨w,rfl⟩ := e.surjective w
  obtain ⟨t,rfl⟩ := e.surjective t
  have he : U.Vanishes B (four x y z w) := by
    intro P n hp
    rw [← U.relabel_row e]
    apply hv
    simpa only [four,Multiset.count_cons,Multiset.count_singleton,e.injective.eq_iff] using hp
  rw [U.relabel_row] at ht
  simpa only [e.injective.eq_iff] using h hn he t ht

variable {k : Type*} [Field k] [Algebra k K] [CharP K 2] [DecidableEq K] {A c : k}

theorem translated_exact (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H ω R L : Point K A c) (hr : R ≠ -R) (hl : 2 • L = R) :
    (translated hc M H ω R hr).FullSupport := by
  have h : translated hc M H ω R hr = translated hc M (ω+H) 0 R hr := by
    simp [translated]
  rw [h]
  intro x y z w B hn hv t ht
  by_contra! hno
  have hz : (four x y z w).count t = 0 := by
    simp [four,hno]
  have hh := Segre.exact_hit hc M (ω+H) R L hr hl x y z w B hn hv t (by rw [hz]; decide)
  rw [hz] at hh
  exact hh ht

end Plane.Covers

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [CharP k 2] [CharP J 2] [CharP L 2] [IsAlgClosed L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}

namespace ChoicePlan.Tracks

variable {T : Type*} [AddCommGroup T] [DecidableEq T]
  {S : Nu.Extension L D n}
  {B : ChoicePlan D T (Point J A S.R.C₁) (Option J) (Fin (q+1))}
  (e : B.Tracks S)

omit [Algebra J L] [IsScalarTower k J L] in
theorem incidence_support (j : Bool) : (e.incidenceCharts j).FullSupport := by
  obtain ⟨U,hU⟩ := e.toAlignment.half_marked
  apply Covers.relabel_exact
  exact Covers.translated_exact _ _ _ _ _ U _ hU

end ChoicePlan.Tracks

namespace Nu.Extension

variable [Fintype J] [DecidableEq k]
  (S : Extension L D n) (P : Square n a q d) (base : k ≃ Fin q)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

theorem geometric_support :
    (S.geometricCharts P base enc ι hι hc true).FullSupport := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  intro x y z w B hB h
  exact ChoicePlan.Tracks.incidence_support (J:=J) (D:=D) (S:=S)
    (T:=Nu.T (π J A S.R.C₁))
    (B:=FinitePlan.rows base enc ι D hc S.R.ne hk hJ)
    (S.frame P base enc ι hι hc) true hB h

/-- A full section certificate for the actual single cofactor chart. -/
theorem geometric_tangent :
    BinarySecant.Tangent.Section (S.geometricPlan P base enc ι hι hc).data q
      (S.geometricCharts P base enc ι hι hc true) :=
  S.tangent_section P base enc ι hι hc (S.geometric_support P base enc ι hι hc)

end Nu.Extension
end BinaryCircle
