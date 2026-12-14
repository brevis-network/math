import BinaryCircle.Spherical
import BinaryCircle.RankMaps

/-!
# Removing the common kernel of the two geometric evaluations

Choose one complement to the common kernel. Every single-evaluation
kernel and every two-direction inverse image contains that common kernel.
Restricting to the same complement subtracts its dimension from all of
them and gives two maps from a plane with trivially intersecting kernels.
-/

noncomputable section

namespace BinaryCircle

open LinearMap Module

universe u

variable {F : Type*} [Field F]

/-- The only dimension input is the difference of two supplied by
Riemann-Roch and duality, before passing to the quotient. -/
structure DoubleEvaluation (F : Type*) [Field F] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  [finite : FiniteDimensional F V]
  plus : V →ₗ[F] F × F
  minus : V →ₗ[F] F × F
  dim : finrank F V = finrank F ↥(plus.ker ⊓ minus.ker) + 2

attribute [instance] DoubleEvaluation.add DoubleEvaluation.mod DoubleEvaluation.finite

namespace DoubleEvaluation

variable (D : DoubleEvaluation F)

def common : Submodule F D.V := D.plus.ker ⊓ D.minus.ker

def c : ℕ := finrank F D.common

/-- A line on each of the two geometric fibers imposes the two scalar
equations given by the corresponding vanishing rows. -/
def m (x y : Option F) : ℕ :=
  finrank F ↥(((Rank.row x).comp D.plus).ker ⊓ ((Rank.row y).comp D.minus).ker)

theorem complement {V U : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup U] [Module F U] {C N : Submodule F V}
    {j : U →ₗ[F] V} (hj : Function.Injective j) (h : IsCompl C j.range) (hle : C ≤ N) :
    finrank F N = finrank F C + finrank F (N.comap j) := by
  have hsub : C ⊔ j.range ⊓ N = N := by
    rw [← sup_inf_assoc_of_le j.range hle,h.sup_eq_top,top_inf_eq]
  have hi : C ⊓ (j.range ⊓ N) = ⊥ := (h.disjoint.mono_right inf_le_left).eq_bot
  have hd := Submodule.finrank_sup_add_finrank_inf_eq C (j.range ⊓ N)
  rw [hsub,hi,finrank_bot,add_zero] at hd
  rw [(Submodule.equivMapOfInjective j hj (N.comap j)).finrank_eq, Submodule.map_comap_eq]
  exact hd

/-- A plane complement with both kernel dimensions and every geometric
modification dimension tracked at once. -/
theorem reduce :
    ∃ E B : Rank.Evaluation F, E.ker ⊓ B.ker = ⊥ ∧
      finrank F D.plus.ker = D.c + Rank.r E ∧
      finrank F D.minus.ker = D.c + Rank.r B ∧
      ∀ x y, D.m x y = D.c + Rank.b E B x y := by
  obtain ⟨L,hL⟩ := D.common.exists_isCompl
  have hd : finrank F L = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hL
    have he : finrank F D.V = finrank F D.common + 2 := D.dim
    omega
  let e : (F × F) ≃ₗ[F] L := LinearEquiv.ofFinrankEq _ _ ((Rank.plane_dim F).trans hd.symm)
  let j := L.subtype.comp e.toLinearMap
  have hj : Function.Injective j := L.subtype_injective.comp e.injective
  have hc : IsCompl D.common j.range := by
    rw [show j.range = L by
      rw [show j = L.subtype.comp e.toLinearMap from rfl,range_comp_of_range_eq_top _ e.range,
        Submodule.range_subtype]]
    exact hL
  refine ⟨D.plus.comp j,D.minus.comp j,?_,?_,?_,?_⟩
  · rw [ker_comp,ker_comp,← Submodule.comap_inf]
    apply bot_unique
    intro v hv
    have hz := Submodule.disjoint_def.mp hc.disjoint (j v) hv (mem_range_self j v)
    exact hj (hz.trans (map_zero j).symm)
  · rw [Rank.r,ker_comp]
    exact complement hj hc inf_le_left
  · rw [Rank.r,ker_comp]
    exact complement hj hc inf_le_right
  · intro x y
    rw [m,Rank.b,Rank.pre,Rank.pre,← LinearMap.comp_assoc j D.plus (Rank.row x),
      ← LinearMap.comp_assoc j D.minus (Rank.row y),
      ker_comp j,ker_comp j,← Submodule.comap_inf]
    apply complement hj hc
    intro v hv
    constructor
    · change Rank.row x (D.plus v) = 0
      rw [show D.plus v = 0 from hv.1,map_zero]
    · change Rank.row y (D.minus v) = 0
      rw [show D.minus v = 0 from hv.2,map_zero]

/-- Symmetry before reduction implies symmetry for the pair of maps
on the plane, since the same integer is subtracted at every point. -/
theorem symmetric_reduce {q : ℕ}
    (hs : ∀ x y, D.m x y = D.m (Rank.σ q y) (Rank.σ q x)) :
    ∃ E B : Rank.Evaluation F, E.ker ⊓ B.ker = ⊥ ∧ Rank.Symmetric q E B ∧
      finrank F D.plus.ker = D.c + Rank.r E ∧
      finrank F D.minus.ker = D.c + Rank.r B ∧
      ∀ x y, D.m x y = D.c + Rank.b E B x y := by
  obtain ⟨E,B,hk,he,hb,hm⟩ := D.reduce
  refine ⟨E,B,hk,?_,he,hb,hm⟩
  intro x y
  apply Nat.add_left_cancel (n := D.c)
  rw [← hm,← hm,hs]

end DoubleEvaluation
end BinaryCircle
