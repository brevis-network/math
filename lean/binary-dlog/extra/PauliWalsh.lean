import PauliBasic
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Translation and trace modulation

The label field has characteristic two. The coefficient field can have
any characteristic other than two. Orthogonality comes from translation
of a finite sum and uses no inner product.
-/

noncomputable section

namespace Pauli

open scoped BigOperators

variable {K : Type} [Field K] [CharP K 2] (F : Type) [Field F]

local instance : Algebra (ZMod 2) K := ZMod.algebra K 2

/-- The signed character of the absolute trace. -/
def χ (a : K) : F :=
  if Algebra.trace (ZMod 2) K a = 0 then 1 else -1

@[simp] theorem χ_zero : χ F (0 : K) = 1 := by simp [χ]

theorem χ_add (a b : K) : χ F (a + b) = χ F a * χ F b := by
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two (Algebra.trace (ZMod 2) K a) with ha | ha <;>
    rcases two (Algebra.trace (ZMod 2) K b) with hb | hb <;>
      simp [χ, map_add, ha, hb, CharTwo.add_self_eq_zero]

@[simp] theorem χ_self (a : K) : χ F a * χ F a = 1 := by
  rw [← χ_add, CharTwo.add_self_eq_zero, χ_zero]

theorem χ_ne_zero (a : K) : χ F a ≠ 0 :=
  left_ne_zero_of_mul (by rw [χ_self F a]; exact one_ne_zero)

theorem cardK_ne_zero (K F : Type) [Field K] [Fintype K] [CharP K 2]
    [Field F] [NeZero (2 : F)] : (Fintype.card K : F) ≠ 0 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero _ (NeZero.ne _)

section Orthogonality

variable [Fintype K] [NeZero (2 : F)]

/-- Translation by a preimage of an element of trace one negates the sum. -/
private theorem χ_cancel {G : Type} [AddCommGroup G] [Fintype G]
    (p : G → K) (hp : ∀ x y, p (x + y) = p x + p y) (hs : Function.Surjective p) :
    ∑ t, χ F (p t) = 0 := by
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 2) K 1
  obtain ⟨v, hv⟩ := hs a
  have hχ : χ F (p v) = -1 := by simp [hv, χ, ha]
  have h : -(∑ t, χ F (p t)) = ∑ t, χ F (p t) := by
    calc
      _ = ∑ t, χ F (p (t + v)) := by
        simp only [hp, χ_add, hχ, mul_neg_one, Finset.sum_neg_distrib]
      _ = _ := Equiv.sum_comp (Equiv.addRight v) (fun t => χ F (p t))
  have h2 : (2 : F) * (∑ t, χ F (p t)) = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne _)

theorem χ_sum [DecidableEq K] (a : K) :
    (∑ t : K, χ F (t * a)) = if a = 0 then (Fintype.card K : F) else 0 := by
  split
  · subst a
    simp
  · rename_i ha
    exact χ_cancel F (fun t => t * a) (fun t u => add_mul t u a)
      (fun b => ⟨b / a, div_mul_cancel₀ _ ha⟩)

end Orthogonality

variable {J : Type} [Fintype J]

local notation "X" => (J → K)

/-- Translate by the first component after reading the modulation sign
at the output coordinate. -/
def walsh (x : X × X) : (X → F) ≃ₗ[F] (X → F) where
  toFun f z := χ F (x.2 ⬝ᵥ z) * f (z + x.1)
  invFun f z := χ F (x.2 ⬝ᵥ (z - x.1)) * f (z - x.1)
  left_inv f := by
    funext z
    simp only [sub_add_cancel, ← mul_assoc, χ_self, one_mul]
  right_inv f := by
    funext z
    simp only [add_sub_cancel_right, ← mul_assoc, χ_self, one_mul]
  map_add' f g := by funext z; simp only [Pi.add_apply, mul_add]
  map_smul' a f := by funext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem walsh_apply (x : X × X) (f : X → F) (z : X) :
    walsh F x f z = χ F (x.2 ⬝ᵥ z) * f (z + x.1) := rfl

@[simp] theorem walsh_zero (f : X → F) : walsh F (0 : X × X) f = f := by
  funext z
  simp [walsh_apply]

theorem walsh_mul (x y : X × X) (f : X → F) :
    walsh F x (walsh F y f) = χ F (y.2 ⬝ᵥ x.1) • walsh F (x + y) f := by
  funext z
  simp only [walsh_apply, Prod.fst_add, Prod.snd_add, Pi.smul_apply, smul_eq_mul,
    add_dotProduct, dotProduct_add, χ_add, add_assoc]
  ring

/-- The multiplier is a unit, so composition acts additively on subspaces. -/
theorem walsh_projective (K F J : Type) [Field K] [CharP K 2] [Field F] [Fintype J] :
    ProjectiveLaw (walsh (K := K) (J := J) F) := by
  constructor
  · intro U
    ext f
    simp only [act, Submodule.mem_map, LinearEquiv.coe_coe, walsh_zero, exists_eq_right]
  · intro x y U
    apply le_antisymm
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      change walsh F x (walsh F y f) ∈ act _ _ _
      rw [walsh_mul]
      exact Submodule.smul_mem _ _ ⟨f, hf, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      apply (Submodule.smul_mem_iff _ (χ_ne_zero F (y.2 ⬝ᵥ x.1))).mp
      change χ F (y.2 ⬝ᵥ x.1) • walsh F (x + y) f ∈ act _ _ _
      rw [← walsh_mul]
      exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩

section Coordinates

variable [Fintype K] [NeZero (2 : F)] [DecidableEq J] [DecidableEq K]

theorem χ_sum_dot (z : X) :
    (∑ u : X, χ F (u ⬝ᵥ z)) = if z = 0 then (Fintype.card X : F) else 0 := by
  split
  · subst z
    simp
  · rename_i hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    refine χ_cancel F (fun u : X => u ⬝ᵥ z) (fun u v => add_dotProduct u v z) ?_
    intro b
    exact ⟨Pi.single j (b / z j), (single_dotProduct _ _ _).trans (div_mul_cancel₀ _ hj)⟩

/-- The coordinate projection at `z`, multiplied by the number of coordinates,
is a linear combination of pure modulations. -/
theorem walsh_single (f : X → F) (z : X) :
    (∑ u : X, χ F (u ⬝ᵥ z) • walsh F (0, u) f) =
      Pi.single z ((Fintype.card X : F) * f z) := by
  funext w
  have hz : z + w = 0 ↔ w = z := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero, eq_comm]
  simp only [Finset.sum_apply, Pi.smul_apply, walsh_apply, add_zero, smul_eq_mul,
    ← mul_assoc, ← χ_add, ← dotProduct_add, ← Finset.sum_mul, χ_sum_dot, Pi.single_apply, hz]
  split
  · subst w
    rfl
  · exact zero_mul _

end Coordinates

/-- A nonzero invariant subspace contains every coordinate vector. We
translate a nonzero value to the target, isolate it, then rescale. -/
theorem walsh_noInvariant (K F J : Type) [Field K] [Fintype K] [CharP K 2]
    [Field F] [NeZero (2 : F)] [Fintype J] :
    NoInvariant (walsh (K := K) (J := J) F) := by
  classical
  intro U hU
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
  have hstable (x : (J → K) × (J → K)) {g : (J → K) → F} (hg : g ∈ U) :
      walsh F x g ∈ U := by
    rw [← hU x]
    exact ⟨g, hg, rfl⟩
  have hc : (Fintype.card (J → K) : F) ≠ 0 := by
    rw [Fintype.card_fun, Nat.cast_pow]
    exact pow_ne_zero _ (cardK_ne_zero K F)
  apply Submodule.eq_top_iff'.mpr
  intro v
  rw [← Finset.univ_sum_single v]
  apply U.sum_mem
  intro w _
  let g := walsh F (z - w, 0) f
  have hg : g ∈ U := hstable _ hf
  have hgw : g w = f z := by simp [g, walsh_apply, add_sub_cancel]
  have hn := mul_ne_zero hc (show g w ≠ 0 by rw [hgw]; exact hz)
  have hm : Pi.single w ((Fintype.card (J → K) : F) * g w) ∈ U := by
    rw [← walsh_single]
    exact U.sum_mem fun u _ => U.smul_mem _ (hstable (0, u) hg)
  have hs := U.smul_mem (v w / ((Fintype.card (J → K) : F) * g w)) hm
  rwa [← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hs

end Pauli
