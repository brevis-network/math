import BinarySecant.Pencil
import BinarySecant.Active
import BinaryCircle.ChartLabels

/-!
# The pencil selected by the finite algorithm

The second representative has no rational double point. The actual
enumerated pairs are fixed or exchanged by Frobenius. Conversely the
factor-index bijection finds each such unordered pair exactly once.
-/

namespace BinarySecant

open BinaryCircle
open BinaryCircle.Boundary

variable {T Γ X J R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]

def RationalPairs (D : Data T Γ X J R) : Prop :=
  ∀ a i, let p := D.pair a i
    (D.σ p.1 = p.1 ∧ D.σ p.2 = p.2) ∨ (D.σ p.1 = p.2 ∧ D.σ p.2 = p.1)

/-- The factor labels enumerate precisely the rational pairs. -/
theorem Pencil.of_indices {D : Data T Γ X J R} {q : ℕ} {u : Rˣ}
    (H : D.Valid q u) (hW : Window (D.b true))
    (ht : RationalPairs D) (hf : D.FactorIndex) : Pencil D := by
  refine ⟨fun t => by rw [← two_nsmul]; exact hW.not_double t,H.anti,H.distinct,H.sum,ht,?_⟩
  intro a x y hs hσ
  obtain ⟨W,he⟩ : ∃ W : Semistable T Γ, W.labels D = (x,y) := by
    rcases hσ with ⟨hx,hy⟩|⟨hx,_⟩
    · obtain ⟨t,rfl⟩ := (D.fixed _).mp hx
      obtain ⟨w,rfl⟩ := (D.fixed _).mp hy
      exact ⟨.pair t w,rfl⟩
    · exact ⟨.conj x,Prod.ext rfl hx⟩
  have h := hf a W (by rw [Semistable.det,he]; exact hs)
  simpa only [Semistable.matches,he,Prod.swap_prod_mk] using h

end BinarySecant

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  [CharP k 2] [CharP L 2] [IsAlgClosed L]

namespace ChoicePlan.Tracks

variable {T Γ X : Type} [AddCommGroup T] [AddCommGroup Γ] [DecidableEq T] [DecidableEq Γ]
  {S : Nu.Extension L D n} {B : ChoicePlan D T Γ X (Fin (q+1))}
  (e : B.Tracks S)

theorem geometric_types (P : Square n a q d) (hk : Fintype.card k = q)
    (ht : ∀ t, t ∈ B.scalar) (hg : ∀ z, z ∈ B.quadratic)
    (hp : B.pair = B.toPointChoices.divisor q) :
    RationalPairs (e.geometric P).data := by
  intro t i
  let p := B.pair (e.α.symm t) i
  have he : (B.geometry.σ p.1 = p.1 ∧ B.geometry.σ p.2 = p.2) ∨
      (B.geometry.σ p.1 = p.2 ∧ B.geometry.σ p.2 = p.1) := by
    have len := e.toAlignment.pairList_length_q hk ht hg
    unfold p
    rw [hp,PointChoices.divisor,B.geometry.pair_getD _ _ len]
    exact B.geometry.pair_cases _ _ _ _ _
  change (Nu.sigma S.R.Z.π' (e.β p.1) = e.β p.1 ∧ Nu.sigma S.R.Z.π' (e.β p.2) = e.β p.2) ∨
    (Nu.sigma S.R.Z.π' (e.β p.1) = e.β p.2 ∧ Nu.sigma S.R.Z.π' (e.β p.2) = e.β p.1)
  simpa only [← e.sigma,e.β.injective.eq_iff] using he

end ChoicePlan.Tracks

namespace Nu.Extension

variable [CharP J 2] [Fintype J] [DecidableEq k]
  (S : Extension L D n) (P : Square n a q d) (base : k ≃ Fin q)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

/-- The second determinant in the actual geometric plan gives a
pencil with the required translations and two-element fibers. -/
theorem geometric_pencil
    (hW : Window ((S.geometricPlan P base enc ι hι hc).data.b true)) :
    Pencil (S.geometricPlan P base enc ι hι hc).data := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hp := (FinitePlan.rows_spec base enc ι hc S.R.ne hk hJ D).2.1
  have htyp := (S.frame P base enc ι hι hc).geometric_types P hk
    (NuImages.scalar_cover base enc ι D hc S.R.ne hk hJ)
    (NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ) hp
  exact Pencil.of_indices (S.geometric_valid P base enc ι hι hc) hW htyp
    (S.geometric_factors P base enc ι hι hc)

end Nu.Extension
end BinaryCircle
