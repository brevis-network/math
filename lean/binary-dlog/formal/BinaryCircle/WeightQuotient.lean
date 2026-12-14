import BinaryCircle.WeightModelMap
import BinaryCircle.WeightTranslate
import BinaryHecke.CoordinateTrace

/-!
# Pullback of rational functions along the cyclic quotient

The two coordinate functions on the quotient pull back to sums over
the rational kernel. The pointwise trace identity proves both their
curve equation and preservation of regular values at every point
outside the kernel.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open BinaryHecke BinaryHecke.Model BinaryHecke.KernelOutside Plane.Local
open scoped WeierstrassCurve.Affine

section Sums

variable {L ι : Type*} [Field L] {W : WeierstrassCurve.Affine L}

theorem Regular.sum {P : W.Point} {hp : P ≠ 0} (s : Finset ι)
    (f : ι → W.FunctionField) (a : ι → L)
    (h : ∀ i, Regular (ev P hp) (f i) (a i)) :
    Regular (ev P hp) (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using regular_coeff hp 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end Sums

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Fintype k]
    [DecidableEq L] {A C : k} {q d n : ℕ}

theorem quotient_cofinite (R : CyclicModel.Realization L A C q d n) :
    ({P | R.Z.φ P ≠ 0}ᶜ : Set (Point L A C)).Finite := by
  have hd : 0 < d := lt_trans (by decide) R.D.large
  have h := QuotientFibres.fibre_card R.Z.φ hd R.D.order R.Z.kernel ⟨0,map_zero _⟩
  have ht : Finite {U // R.Z.φ U = 0} := Nat.finite_of_card_ne_zero (h.trans_ne hd.ne')
  apply Set.finite_coe_iff.mp
  simp only [Set.compl_ofPred, ne_eq, not_not]
  exact ht

variable [CharP k 2] [CharP L 2] [IsAlgClosed L]

local notation "W" => ((curve A C)⁄L)
local notation "FF" => WeierstrassCurve.Affine.FunctionField ((curve A C)⁄L)

theorem quotient_field_all (hc : C ≠ 0) (hd : d = 2*n)
    (R : CyclicModel.Realization L A C q d n) (hs : Function.Surjective R.Z.φ) :
    ∃ ρ : ((curve A R.C₁)⁄L).FunctionField →+* FF,
      (∀ a, ρ (coefficient ((curve A R.C₁)⁄L) a) = coefficient W a) ∧
      ρ (fieldX ((curve A R.C₁)⁄L)) =
        ∑ i ∈ Finset.range d, Translation.shift hc (i • R.D.Q) (fieldX W) ∧
      ρ (fieldY ((curve A R.C₁)⁄L)) =
        ∑ i ∈ Finset.range d, Translation.shift hc (i • R.D.Q) (fieldY W) ∧
      ∀ P (hp : P ≠ 0) (hp' : R.Z.φ P ≠ 0) f a, Regular (ev (R.Z.φ P) hp') f a →
        Regular (ev P hp) (ρ f) a := by
  let _ := infinite_points (L := L) A R.ne
  let s := {P | R.Z.φ P ≠ 0}
  have ho (P) (hP : P ∈ s) : Outside R.D.Q P := by
    by_contra h
    exact hP ((R.Z.kernel P).mpr ((not_outside (lt_trans (by decide) R.D.large) R.D.order).mp h))
  have hf (P) (hP : P ∈ s) : P ≠ 0 ∧ R.Z.φ P ≠ 0 := ⟨(ho P hP).ne,hP⟩
  let X := ∑ i ∈ Finset.range d, Translation.shift hc (i • R.D.Q) (fieldX W)
  let Y := ∑ i ∈ Finset.range d, Translation.shift hc (i • R.D.Q) (fieldY W)
  have hx (P) (hP : P ∈ s) : Regular (ev P (hf P hP).1) X (x (R.Z.φ P)) := by
    rw [(CoordinateTrace.coordinates hd R P (ho P hP)).1, PairedSum.cosetSum]
    exact Regular.sum _ _ _ fun i =>
      Translation.regular hc _ _ _ (ho P hP i) _ _ (fieldX_regular (ho P hP i))
  have hy (P) (hP : P ∈ s) : Regular (ev P (hf P hP).1) Y (y (R.Z.φ P)) := by
    rw [(CoordinateTrace.coordinates hd R P (ho P hP)).2, PairedSum.cosetSum]
    exact Regular.sum _ _ _ fun i =>
      Translation.regular hc _ _ _ (ho P hP i) _ _ (fieldY_regular (ho P hP i))
  obtain ⟨ρ,hc',h₁,h₂,hr⟩ := field_of_regular hc R.ne R.Z.φ s
    (infinite_image_of_cofinite hs (quotient_cofinite R)) hf X Y hx hy
  exact ⟨ρ,hc',h₁,h₂,fun P _ hp' => hr P hp'⟩

theorem quotient_field (hc : C ≠ 0) (hd : d = 2*n)
    (R : CyclicModel.Realization L A C q d n) (hs : Function.Surjective R.Z.φ) :
    ∃ ρ : ((curve A R.C₁)⁄L).FunctionField →+* FF,
      (∀ a, ρ (coefficient ((curve A R.C₁)⁄L) a) = coefficient W a) ∧
      ρ (fieldX ((curve A R.C₁)⁄L)) =
        ∑ i ∈ Finset.range d, Translation.shift hc (i • R.D.Q) (fieldX W) ∧
      ∃ s : Set (Point L A C), sᶜ.Finite ∧
        ∀ P ∈ s, ∃ (hp : P ≠ 0) (hp' : R.Z.φ P ≠ 0),
          ∀ f a, Regular (ev (R.Z.φ P) hp') f a → Regular (ev P hp) (ρ f) a := by
  obtain ⟨ρ,hc',h₁,_,hr⟩ := quotient_field_all hc hd R hs
  refine ⟨ρ,hc',h₁,_,quotient_cofinite R,fun P hP => ?_⟩
  have hp : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  exact ⟨hp,hP,hr P hp hP⟩

end BinaryCircle.Weight.Divisors.Weierstrass
