import BinaryCircle.FinitePlan
import BinaryCircle.ChoicePairs
import BinaryCircle.ChoiceCover
import BinaryCircle.BoundaryProfile

/-!
# The unique row index of a geometric factor pair

A pair of geometric line factors either consists of two fixed points
or is interchanged by Frobenius. The actual indexing lists contain
each unordered pair once, including a repeated fixed point.
-/

namespace BinaryCircle

open BinaryHermite BinaryHecke BinaryHecke.Model Boundary

section

variable {T Γ I X R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]

theorem Boundary.Semistable.conjugate_pair (W : Semistable T Γ) (D : Data T Γ X I R) :
    let p := W.labels D
    (D.σ p.1 = p.1 ∧ D.σ p.2 = p.2) ∨ (D.σ p.1 = p.2 ∧ D.σ p.2 = p.1) := by
  have hf (t : T) := (D.fixed _).mpr ⟨t,rfl⟩
  cases W with
  | pair x y => exact Or.inl ⟨hf x,hf y⟩
  | self x _ => exact Or.inl ⟨hf x,hf x⟩
  | conj x => exact Or.inr ⟨rfl,D.invol _⟩

def Data.FactorIndex (D : Data T Γ X I R) : Prop :=
  ∀ (t : T) (W : Semistable T Γ), W.det D = D.ι t → ∃! i, W.matches D (D.pair t i)

end

namespace ChoicePlan.Tracks

variable {q d a n : ℕ} {k K L X : Type} {T Γ : Type*}
  [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L] [Fintype k] [DecidableEq K] [DecidableEq L]
  [CharP k 2] [CharP L 2] [IsAlgClosed L]
  [AddCommGroup T] [AddCommGroup Γ] [DecidableEq T] [DecidableEq Γ]
  {A C : k} {D : Elliptic.Data q d (Point K A C) K}
  {B : ChoicePlan D T Γ X (Fin (q+1))} {S : Nu.Extension L D n} (e : B.Tracks S)

theorem factor_index (P : Square n a q d)
    (hk : Fintype.card k = q) (ht : ∀ t, t ∈ B.scalar) (hg : ∀ z, z ∈ B.quadratic)
    (hp : B.pair = B.toPointChoices.divisor q)
    (t : S.Twist) (W : Semistable S.Twist S.Quadratic)
    (hd : W.det (e.geometric P).data = (e.geometric P).data.ι t) :
    ∃! i, W.matches (e.geometric P).data ((e.geometric P).data.pair t i) := by
  let R := (e.geometric P).data
  let p := W.labels R
  have len := e.toAlignment.pairList_length_q hk ht hg
  have hs : e.β.symm p.1 + e.β.symm p.2 = B.geometry.ι (e.α.symm t) := by
    apply e.β.injective
    rw [map_add,e.β.apply_symm_apply,e.β.apply_symm_apply,e.incl,e.α.apply_symm_apply]
    exact hd
  have hσ (x y : S.Quadratic) (h : R.σ x = y) :
      B.geometry.σ (e.β.symm x) = e.β.symm y := by
    apply e.β.injective
    rw [e.sigma,e.β.apply_symm_apply,e.β.apply_symm_apply]
    exact h
  have hc := B.geometry.pair_cover B.scalar B.quadratic len ht hg hs
    ((W.conjugate_pair R).imp (fun h => ⟨hσ _ _ h.1,hσ _ _ h.2⟩)
      (fun h => ⟨hσ _ _ h.1,hσ _ _ h.2⟩))
  have hi (i : Fin (q+1)) : W.matches R (R.pair t i) ↔
      B.geometry.pair B.scalar B.quadratic len (e.α.symm t) i = (e.β.symm p.1,e.β.symm p.2) ∨
      B.geometry.pair B.scalar B.quadratic len (e.α.symm t) i = (e.β.symm p.2,e.β.symm p.1) := by
    change ((e.β (B.pair (e.α.symm t) i).1,e.β (B.pair (e.α.symm t) i).2) = p ∨
      (e.β (B.pair (e.α.symm t) i).1,e.β (B.pair (e.α.symm t) i).2) = p.swap) ↔ _
    rw [hp,PointChoices.divisor,B.geometry.pair_getD _ _ len]
    simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,e.β.eq_symm_apply]
  obtain ⟨i,hi₀,hu⟩ := hc
  exact ⟨i,(hi i).mpr hi₀,fun j hj => hu j ((hi j).mp hj)⟩

theorem factors (P : Square n a q d)
    (hk : Fintype.card k = q) (ht : ∀ t, t ∈ B.scalar) (hg : ∀ z, z ∈ B.quadratic)
    (hp : B.pair = B.toPointChoices.divisor q) :
    (e.geometric P).data.FactorIndex :=
  e.factor_index P hk ht hg hp

end ChoicePlan.Tracks
end BinaryCircle
