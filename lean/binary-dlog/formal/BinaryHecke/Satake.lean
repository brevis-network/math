import BinaryHecke.BridgePadic
import BinaryHecke.TraceClosure

/-!
# From the generic Satake formulas to the integral trace input

An index type `Place` enumerates all good places. Only the finite
subfamily selected by `index` is needed in a matrix. Frobenius at a
test point may be any conjugate of the chosen representative.
-/

namespace BinaryHecke.Bridge

open BinaryKummer Parameters Cocycle GaloisBound Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G : Type*} [Group G] [TopologicalSpace G]
  {T S : Type*} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]
  [CommRing S] [TopologicalSpace S] [T2Space S]
  {J I E : Type*}

/-- The generic eigenvalue formulas at all good places. The determinant
is fixed and the Frobenius conjugacy classes are dense. -/
structure Satake (χ : PadicCharacter p e N s) (π : G →* DihedralGroup N)
    (aug : T →ₐ[ℤ_[p]] ℤ_[p]) (v : I → T) (φ : E → I) (frob : E → G)
    (ι : T →+* S) (σ : G →* (M S)ˣ) (Place : Type*) where
  injective : Function.Injective ι
  continuous : Continuous ι
  deck : IsLocallyConstant π
  trace : Continuous (fun g => (σ g).val.trace)
  determinant : ∀ g, (σ g).val.det = ι (algebraMap ℤ_[p] T (χ.integral π g).val.det)
  Fr : Place → G
  dense : Dense {g | ∃ j, IsConj (Fr j) g}
  degree : Place → ℕ
  operator : Place → T
  generic : ∀ j, ι (operator j) =
    ι (algebraMap ℤ_[p] T (((s : ℤ_[p])^4)^degree j)) * (σ (Fr j)).val.trace
  old : ∀ j, aug (operator j) = ((s : ℤ_[p])^4)^degree j * (χ.integral π (Fr j)).val.trace
  index : I → Place
  finite : ∀ i, v i = operator (index i)
  rational : ∀ x, degree (index (φ x)) = 1 ∧ IsConj (Fr (index (φ x))) (frob x)

variable {χ : PadicCharacter p e N s} {π : G →* DihedralGroup N}
  {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {v : I → T} {φ : E → I} {frob : E → G}
  {ι : T →+* S} {σ : G →* (M S)ˣ}

namespace Satake

variable (H : Satake χ π aug v φ frob ι σ J)

include H

omit [T2Space S] in
theorem determinant_one {g : G} (hg : π g = r 1) : (σ g).val.det = 1 := by
  rw [H.determinant]
  have hd : (χ.integral π g).val.det = 1 := by
    rw [PadicCharacter.integral, inflate, MonoidHom.comp_apply, hg, det_rotation]
  rw [hd, map_one, map_one]

omit [T2Space S] in
theorem old_continuous : Continuous fun g => (χ.integral π g).val.trace :=
  (H.deck.comp (fun x => (Dihedral.repr χ.u χ.period x).val.trace)).continuous

variable [T2Space T] [IsTopologicalAddGroup T] [ContinuousSMul ℤ_[p] T]
  [Module.Finite ℤ_[p] T]

/-- Both generic and old traces descend simultaneously to the integral
algebra. The same identification works on every rational point column. -/
theorem descend (P : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C) :
    ∃ (τ : G → T) (u : ℤ_[p]ˣ), Continuous τ ∧ (∀ g, ι (τ g) = (σ g).val.trace) ∧
      (∀ g, aug (τ g) = (χ.integral π g).val.trace) ∧
      (∀ i, v i = ((s : ℤ_[p])^4)^H.degree (H.index i) • τ (H.Fr (H.index i))) ∧
      ∀ x, v (φ x) = u.val • τ (frob x) := by
  have hs : s ≤ q := by rw [P.q_eq]; exact Nat.le_self_pow (by decide) _
  have hu : IsUnit ((s : ℤ_[p])^4) :=
    (P.padic_unit (by have := P.s_large; omega : 0 < s) (hs.trans P.q_le)
      ((dvd_pow_self p he.ne').trans hd)).pow 4
  obtain ⟨τ, hc, ht, ho, hall⟩ :=
    TraceLift.of_dense_frobenius ι H.injective H.continuous aug σ (χ.integral π)
      H.trace H.old_continuous H.Fr H.dense H.operator
      (fun j => ((s : ℤ_[p])^4)^H.degree j) (fun _ => hu.pow _) H.generic H.old
  refine ⟨τ, hu.unit, hc, ht, ho, fun i => (H.finite i).trans (hall _), fun x => ?_⟩
  have hr := H.generic (H.index (φ x))
  rw [(H.rational x).1,pow_one] at hr
  rw [H.finite, hu.unit_spec]
  exact TraceLift.weighted_of_conjugate ι H.injective σ τ ht (H.rational x).2 _ _ hr

end Satake
end BinaryHecke.Bridge
