import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

/-!
Finite averages and subspaces for signed-line rank compression.
The label field `K` and the coefficient field `F` are independent.
-/

noncomputable section

namespace Pauli

open scoped BigOperators

variable {F E H K : Type} [Field F] [AddCommGroup E] [Module F E]

/-- Real-valued dimension for finite averages. -/
def rdim (U : Submodule F E) : ℝ := (Module.finrank F U : ℝ)

/-- Transport of a subspace by a linear equivalence. -/
def act (g : H → E ≃ₗ[F] E) (x : H) (U : Submodule F E) : Submodule F E :=
  U.map (g x).toLinearMap

theorem rdim_nonneg (U : Submodule F E) : 0 ≤ rdim U := Nat.cast_nonneg _

@[simp] theorem rdim_act (g : H → E ≃ₗ[F] E) (x : H) (U : Submodule F E) :
    rdim (act g x U) = rdim U := by
  unfold act rdim
  rw [(g x).finrank_map_eq]

theorem act_sup (g : H → E ≃ₗ[F] E) (x : H) (U V : Submodule F E) :
    act g x (U ⊔ V) = act g x U ⊔ act g x V := Submodule.map_sup U V _

theorem act_inf (g : H → E ≃ₗ[F] E) (x : H) (U V : Submodule F E) :
    act g x (U ⊓ V) = act g x U ⊓ act g x V := Submodule.map_inf _ (g x).injective

theorem act_iSup {ι : Type} (g : H → E ≃ₗ[F] E) (x : H) (U : ι → Submodule F E) :
    act g x (⨆ i, U i) = ⨆ i, act g x (U i) := Submodule.map_iSup _ _

section Dimension

variable [FiniteDimensional F E]

theorem rdim_mono {U V : Submodule F E} (h : U ≤ V) : rdim U ≤ rdim V :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

theorem rdim_sup_inf (U V : Submodule F E) :
    rdim (U ⊔ V) + rdim (U ⊓ V) = rdim U + rdim V := by
  unfold rdim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U V

theorem rdim_sup_le (U V : Submodule F E) : rdim (U ⊔ V) ≤ rdim U + rdim V :=
  (le_add_of_nonneg_right (rdim_nonneg (U ⊓ V))).trans_eq (rdim_sup_inf U V)

theorem rdim_le (U : Submodule F E) : rdim U ≤ (Module.finrank F E : ℝ) :=
  Nat.cast_le.mpr U.finrank_le

end Dimension

variable [AddCommGroup H]

/-- Any projective scalars disappear after passing to subspaces. -/
structure ProjectiveLaw (g : H → E ≃ₗ[F] E) : Prop where
  zero : ∀ U, act g 0 U = U
  add : ∀ x y U, act g x (act g y U) = act g (x + y) U

def NoInvariant (g : H → E ≃ₗ[F] E) : Prop :=
  ∀ U : Submodule F E, (∀ x, act g x U = U) → U = ⊥ ∨ U = ⊤

variable [Field K] [Module K H]

def spread (g : H → E ≃ₗ[F] E) (U : K → Submodule F E) (x : H) : Submodule F E :=
  ⨆ t, act g (t • x) (U t)

variable [Fintype K]

def gap (g : H → E ≃ₗ[F] E) (U : K → Submodule F E) (x : H) : ℝ :=
  (∑ t, rdim (U t)) - rdim (spread g U x)

def defect [Fintype H] (g : H → E ≃ₗ[F] E) (U : K → Submodule F E) : ℝ :=
  𝔼 x, gap g U x

end Pauli
