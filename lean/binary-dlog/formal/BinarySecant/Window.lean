import BinarySecant.Active
import BinarySecant.TwistOrder
import BinaryCircle.GeometricPlan
import BinaryCircle.ChoiceCover

/-!
# The pencil chosen by the finite search is an odd pencil

The first representative is zero and the two representatives cover
the rational group modulo doubles. For a group of order 4k+2 this
forces the second representative to lie outside the doubling image.
The representative itself need not be a two-torsion point.
-/

namespace BinarySecant.Window

variable {T T' : Type*} [AddCommGroup T] [AddCommGroup T']

theorem of_cover (b : Bool → T) (hsize : Nat.card T % 4 = 2) (h₀ : b false = 0)
    (hc : ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = b j) : Window (b true) := by
  let _ : Finite T := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨hsize,?_⟩
  intro x hx
  have hb : ∀ j, ∃ t : T, 2 • t = b j := by
    rintro (_|_)
    · exact ⟨0,(smul_zero _).trans h₀.symm⟩
    · exact ⟨x,hx⟩
  have hs : Function.Surjective (fun z : T => 2 • z) := by
    intro c
    obtain ⟨j,t,ht⟩ := hc c
    obtain ⟨w,hw⟩ := hb j
    exact ⟨w-t,by change 2 • (w-t) = c; rw [nsmul_sub,hw,← ht,add_sub_cancel_right]⟩
  obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card' (G:=T) 2 (by omega)
  have he : z = 0 := Finite.injective_iff_surjective.mpr hs (by
    rw [← hz,addOrderOf_nsmul_eq_zero,smul_zero])
  simp [he] at hz

theorem transport {z : T} (H : Window z) (f : T ≃+ T') : Window (f z) where
  size := by rw [← Nat.card_congr f.toEquiv,H.size]
  not_double x hx := H.not_double (f.symm x)
    (f.injective (by rw [map_nsmul,f.apply_symm_apply,hx]))

theorem pullback {z : T} (f : T ≃+ T') (H : Window (f z)) : Window z := by
  simpa using H.transport f.symm

theorem transport_active (f : T ≃+ T') (x : T) : active (f x) ↔ active x := by
  simp only [active,map_ne_zero_iff f f.injective]
  constructor
  · rintro ⟨hx,t,ht⟩
    exact ⟨hx,f.symm t,f.injective (by rw [map_nsmul,f.apply_symm_apply,ht])⟩
  · rintro ⟨hx,t,ht⟩
    exact ⟨hx,f t,by rw [← map_nsmul,ht]⟩

def activeEquiv (f : T ≃+ T') : Active T ≃ Active T' where
  toFun r := ⟨f r.val,(transport_active f _).mpr r.property⟩
  invFun s := ⟨f.symm s.val,(transport_active f.symm _).mpr s.property⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

@[simp] theorem activeEquiv_index (f : T ≃+ T') (r : Active T) :
    index (activeEquiv f r) = f (index r) := (map_nsmul f _ _).symm

end BinarySecant.Window

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [CharP k 2] [CharP J 2] [CharP L 2]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D n) (P : Square n a q d)
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

/-- The coefficient labels use the actual search representative. -/
theorem geometric_window_of_size (hsize : Nat.card S.Twist % 4 = 2) :
    Window ((S.geometricPlan P base enc ι hι hc).data.b true) := by
  let e := S.frame P base enc ι hι hc
  refine Window.of_cover _ hsize ?_ ?_
  · change e.α 0 = 0
    exact map_zero _
  · have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
    have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
    exact e.representatives P (NuImages.scalar_cover base enc ι D hc S.R.ne hk hJ)

variable [IsAlgClosed L] {s : ℕ}

/-- The prescribed curve order makes the geometric center odd. -/
theorem geometric_window (sz : BinaryTwo.Size d s) (hq : q = s*s)
    (hm : Kloosterman.count A C = BinarySecant.Parameters.order d q) :
    Window ((S.geometricPlan P base enc ι hι hc).data.b true) :=
  S.geometric_window_of_size P base enc ι hι hc
    (S.twist_mod_four hc ((Fintype.card_congr base).trans (Fintype.card_fin _)) sz hq hm)

include S hι in
/-- The very same property holds for the finite layout used by the solver. -/
theorem finite_window [CharP K 2] (sz : BinaryTwo.Size d s) (hq : q = s*s)
    (hm : Kloosterman.count A C = BinarySecant.Parameters.order d q) :
    Window ((FinitePlan.layout base enc ι D hc P).plan.data.b true) := by
  rw [FinitePlan.layout,S.coefficient_selected P base,FinitePlan.layoutAt_eq]
  exact Window.pullback (S.frame P base enc ι hι hc).α
    (S.geometric_window P base enc ι hι hc sz hq hm)

end BinaryCircle.Nu.Extension
