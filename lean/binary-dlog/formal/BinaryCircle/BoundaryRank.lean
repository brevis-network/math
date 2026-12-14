import BinaryCircle.Boundary
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projective kernels in the two-step flag calculation

At a rational line the three counts are the numbers of projective
points of the kernels of the first map, the second map and their
composition. When the first map is singular, the nonalignment
condition says that its image misses the second kernel. This implies
the two alternatives in the boundary calculation by rank-nullity.
-/

noncomputable section

namespace BinaryCircle.Boundary

open LinearMap Module

variable {k U V W : Type*} [Field k] [Finite k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k V]

/-- Number of rational projective points in the kernel of a linear map. -/
def lines (f : U →ₗ[k] V) : ℕ := Nat.card (Projectivization k f.ker)

omit [FiniteDimensional k V] in
private theorem lines_zero {f : U →ₗ[k] V} (hi : Function.Injective f) :
    lines f = 0 := by
  have ht := Submodule.finrank_eq_zero.mpr (ker_eq_bot.mpr hi)
  simp [lines,Projectivization.card_of_finrank k _ ht]

omit [FiniteDimensional k V] in
private theorem lines_one (hU : finrank k U = 2) {f : U →ₗ[k] V}
    (hf : f≠0) (hn : ¬ Function.Injective f) : lines f = 1 := by
  have hker : finrank k f.ker ≠ 0 := by
    rw [ne_eq,Submodule.finrank_eq_zero,ker_eq_bot]
    exact hn
  have hran : finrank k f.range ≠ 0 := by
    rw [ne_eq,Submodule.finrank_eq_zero,range_eq_bot]
    exact hf
  have he := finrank_range_add_finrank_ker f
  have ht : finrank k f.ker = 1 := by omega
  simp [lines,Projectivization.card_of_finrank k _ ht]

private theorem composite_of_injective (hU : finrank k U = 2) (hV : finrank k V = 2)
    {f : U →ₗ[k] V} (hi : Function.Injective f) (g : V →ₗ[k] W) :
    lines (g.comp f) = lines g := by
  have hr := range_eq_top.mpr
    ((injective_iff_surjective_of_finrank_eq_finrank (hU.trans hV.symm)).mp hi)
  have h₀ := finrank_range_add_finrank_ker (g.comp f)
  rw [range_comp_of_range_eq_top g hr] at h₀
  have h₁ := finrank_range_add_finrank_ker g
  have he : finrank k (g.comp f).ker = finrank k g.ker := by omega
  exact (Projectivization.card_of_finrank k _ he).trans
    (Projectivization.card_of_finrank k _ rfl).symm

/-- The first map has rank one or two. In the rank-one case it
suffices to know the composite is nonzero. -/
theorem boundary_count (hU : finrank k U = 2) (hV : finrank k V = 2)
    {f : U →ₗ[k] V} {g : V →ₗ[k] W} (hf : f≠0)
    (hfg : ¬ Function.Injective f → g.comp f ≠ 0) :
    (lines f = 0 ∧ lines (g.comp f) = lines g) ∨
    (lines f = 1 ∧ lines (g.comp f) = 1 ∧ (lines g = 0 ∨ lines g = 1)) := by
  by_cases hi : Function.Injective f
  · exact Or.inl ⟨lines_zero hi,composite_of_injective hU hV hi g⟩
  have hg : g ≠ 0 := by
    rintro rfl
    exact hfg hi (by simp)
  have hn : ¬ Function.Injective (g.comp f) := by
    intro h
    exact hi (fun _ _ e => h (congrArg g e))
  refine Or.inr ⟨lines_one hU hf hi,lines_one hU (hfg hi) hn,?_⟩
  by_cases hg' : Function.Injective g
  · exact Or.inl (lines_zero hg')
  · exact Or.inr (lines_one hV hg hg')

omit [Finite k] [FiniteDimensional k U] [FiniteDimensional k V] in
theorem composite_ne_zero {f : U →ₗ[k] V} {g : V →ₗ[k] W} (hf : f≠0)
    (hs : Disjoint f.range g.ker) : g.comp f ≠ 0 := by
  intro h
  apply hf
  ext x
  exact Submodule.disjoint_def.mp hs (f x) (mem_range_self _ _)
    (mem_ker.mpr (DFunLike.congr_fun h x))

/-- The projective counts for a family of pairs of linear maps give
the exact hypothesis used by `Data.Solves.upper`. -/
theorem Counts.of_maps {T X : Type*} {z : T → X} {n : X → ℕ} {e e' : T → ℕ}
    (hU : finrank k U = 2) (hV : finrank k V = 2)
    (F : T → U →ₗ[k] V) (G : T → V →ₗ[k] W)
    (hf : ∀ t, F t ≠ 0) (hsep : ∀ t, ¬ Function.Injective (F t) →
      Disjoint (F t).range (G t).ker)
    (he : ∀ t, e t = lines (F t)) (he' : ∀ t, e' t = lines (G t))
    (hn : ∀ t, n (z t) = lines ((G t).comp (F t))) : Counts z n e e' := by
  intro t
  rw [he,he',hn]
  exact boundary_count hU hV (hf t) (fun h => composite_ne_zero (hf t) (hsep t h))

end BinaryCircle.Boundary
