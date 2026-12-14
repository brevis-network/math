import BinaryHermite.OddChains
import BinaryHermite.OddMaps

/-!
# Comparison rows from chains and geometric evaluations

The three inputs behind the rectangular relations serve separate
purposes. Reversal of lattice chains gives the adjoint, switching
two distinct directions gives the mixed composition identity, and
the local Hom evaluations give the vanishing on the old vector.
-/

namespace BinaryHermite.OddHecke

open Matrix

universe u v

variable {Γ X E H T Y F K O W : Type*} {q L : ℕ}

/-- For distinct places it suffices to match the final bundles up
to a twist. At equal places the identity permutation works. -/
theorem switch_of_twist [VAdd T O] (tag : O → Option F) (source : E → W)
    (upper : T → W → Fin (q+1) → O) (lower : T → Y → Fin (q+1) → E)
    (ht : ∀ (t : T) z, tag (t +ᵥ z) = tag z)
    (h : ∀ a b, a ≠ b → ∀ y, ∃ π : Equiv.Perm (Fin (q+1) × Fin (q+1)),
      ∀ i, ∃ t : T, upper b (source (lower a y i.1)) i.2 =
        t +ᵥ upper a (source (lower b y (π i).1)) (π i).2) :
    Switch tag source upper (fun a y i => some (lower a y i)) := by
  intro a b y
  by_cases he : a = b
  · subst b
    exact ⟨Equiv.refl _,fun _ => rfl⟩
  obtain ⟨π,hπ⟩ := h a b he y
  refine ⟨π,?_⟩
  intro i
  obtain ⟨t,he⟩ := hπ i
  change tag (upper b (source (lower a y i.1)) i.2) =
    tag (upper a (source (lower b y (π i).1)) (π i).2)
  rw [he,ht]

namespace Flags

variable [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [DecidableEq X]
  [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq F]
  [Field K] [CharP K 2] [IsAlgClosed K] {u₀ : (ZMod (L^2))ˣ}

/-- The rectangular comparison laws constructed from the two
geometric counts and the single-place evaluation models. -/
def rowsOfChains (P : Flags Γ X E H q u₀)
    (σ : Γ →+ Γ) (A : Γ) (ha : σ A = -A)
    (hm : P.data.η A = u₀^2 ∨ (P.data.η A)⁻¹ = u₀^2) (hu : IsUnit (u₀.val^2-1))
    (tag : O → Option F) (source : E → W) (upper : T → W → Fin (q+1) → O)
    (targets : F → Finset Y) (c : Y → ZMod (L^2))
    (lower : T → Y → Fin (q+1) → Option E)
    (hbal : Chains.{v} P.w c tag source upper targets lower)
    (hcomm : Switch tag source upper lower)
    (ρ : Fin (q+1) → Option K) (hρ : Function.Injective ρ)
    (hfix : ∀ x, x ∈ Set.range ρ ↔ BinaryCircle.Rank.σ q x = x)
    (hdir : ∀ i g, ∀ y ∈ targets g, GeometricRow.{u} P σ ρ (lower i y)) :
    Rows P (upperMatrix L tag source upper) := by
  refine P.rowsOfMaps (Y:=Y) σ A ha hm hu _ (reverseMatrix targets c lower)
    (fun _ => -1) hbal.balance (hcomm.commute targets c) ρ hρ hfix ?_
  intro i g
  exact ⟨targets g,c,lower i,reverse_apply targets c lower i g,hdir i g⟩

end Flags
end BinaryHermite.OddHecke
