import BinaryHecke.TraceLift
import Mathlib.RingTheory.Henselian

/-!
# Lifting the diagonal roots over a Henselian Hecke algebra

The specialization need not be the residue map. A unit derivative
gives a root with the required reduction in the residue field, and
separation from the other root then forces the prescribed specialization
in the entire target ring.
-/

namespace BinaryHecke.TraceLift

open Polynomial IsLocalRing BinaryHecke.Cocycle

variable {G T S A : Type*} [Group G] [CommRing T] [CommRing S] [CommRing A]
  [HenselianLocalRing T] [Nontrivial A]

/-- Lift two specified, separated roots through a surjective local map.
No division by two occurs. -/
theorem roots (σ : T →+* A) (href : ∀ x, IsUnit (σ x) → IsUnit x)
    (hsurj : Function.Surjective σ) (t d : T) (u v : A)
    (ht : σ t = u+v) (hd : σ d = u*v) (hu : IsUnit (u-v)) :
    ∃ α β : T, t = α+β ∧ d = α*β ∧ σ α = u ∧ σ β = v := by
  obtain ⟨x,hx⟩ := hsurj u
  let P : T[X] := X^2 + (C d - C t * X)
  have hmon : P.Monic := by
    have hn : (C d - C t * X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le t X).trans (by simp))
    exact monic_X_pow_add (degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (show (C d - C t * X).natDegree < 2 by omega)))
  have hp : P.eval x ∈ maximalIdeal T := by
    rw [mem_maximalIdeal,mem_nonunits_iff]
    intro he
    have hz : σ (P.eval x) = 0 := by
      simp only [P,eval_add,eval_pow,eval_X,eval_sub,eval_C,eval_mul,
        map_add,map_pow,map_sub,map_mul,ht,hd,hx]
      ring
    have hi := he.map σ
    rw [hz] at hi
    exact not_isUnit_zero hi
  have hder : P.derivative.eval x = 2*x-t := by simp [P,derivative_sq,sub_eq_add_neg]
  have hunit : IsUnit (P.derivative.eval x) := by
    apply href
    rw [hder,map_sub,map_mul,map_ofNat,hx,ht,show 2*u-(u+v) = u-v by ring]
    exact hu
  obtain ⟨α,hα,hclose⟩ := HenselianLocalRing.is_henselian P hmon x hp hunit
  have hprod : d = α * (t-α) := by
    simp only [IsRoot,P,eval_add,eval_sub,eval_C,eval_X,eval_pow,eval_mul] at hα
    linear_combination hα
  have hsep : IsUnit (σ α - v) := by
    have hnear : IsUnit ((α+x-t) + -(α-x)) := by
      rw [show α+x-t + -(α-x) = 2*x-t by ring, ← hder]
      exact hunit
    have hn : ¬IsUnit (-(α-x)) :=
      (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp ((maximalIdeal T).neg_mem hclose)))
    have hi := (isUnit_or_isUnit_of_isUnit_add hnear).resolve_right hn
    have he := hi.map σ
    rw [map_sub,map_add,hx,ht,show σ α+u-(u+v) = σ α-v by ring] at he
    exact he
  have hsa : σ α = u := by
    have h := congrArg σ hprod
    rw [hd,map_mul,map_sub,ht] at h
    apply hsep.mul_left_cancel
    linear_combination h
  refine ⟨α,t-α,by ring,hprod,hsa,?_⟩
  rw [map_sub,ht,hsa,add_sub_cancel_left]

/-- The test element h has determinant one and two distinct diagonal
entries after specialization. The second element acts by exchange. -/
theorem henselian_realize (ι : T →+* S) (hi : Function.Injective ι)
    (σ : T →+* A) (href : ∀ x, IsUnit (σ x) → IsUnit x)
    (hsurj : Function.Surjective σ)
    (π : G →* (M S)ˣ) (π₀ : G →* (M A)ˣ) (t : G → T)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, σ (t g) = (π₀ g).val.trace)
    (h s : G) (u : Aˣ) (hd : (π h).val.det = 1)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap A)
    (hu : IsUnit (u.val - (u⁻¹).val)) :
    ∃ ρ : G →* (M T)ˣ, (∀ g, (ρ g).val.trace = t g) ∧
      (∀ g, ι (ρ g).val.det = (π g).val.det) ∧
      (∀ g, (ρ g).val.map σ = (π₀ g).val) := by
  have htr : σ (t h) = u.val + (u⁻¹).val := by rw [ht₀,hh,Matrix.trace_fin_two]; rfl
  have hd' : σ 1 = u.val*(u⁻¹).val := by rw [map_one,Units.mul_inv]
  obtain ⟨α,β,he,hprod,ha,hb⟩ := roots σ href hsurj (t h) 1 _ _ htr hd' hu
  exact realize ι hi σ href π π₀ t ht ht₀ h s α β u he
    (by rw [← hprod,map_one,hd]) hh hs ha hb hu

end BinaryHecke.TraceLift
