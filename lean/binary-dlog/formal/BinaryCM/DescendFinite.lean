import BinaryCM.Base
import BinarySecant.Existence

/-!
# Descent of a generator on the ordinary binary model

If the generator is `(u,0)`, the quadratic coefficient is `u + a₆/u²`.
Thus both coefficients descend as soon as `u` and `a₆` are fixed by
Frobenius. An elementary count determines the group order exactly.
-/

noncomputable section
namespace BinaryCM.Descend

open WeierstrassCurve Finset

variable {k K : Type*} [Field k] [Fintype k] [Field K] {m : ℕ}

/-- At most two affine points occur above any abscissa. -/
theorem card_bounds (W : Affine k) : 0 < Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card k + 1 := by
  classical
  let e : W.Point ≃ Option {p : k × k // W.Nonsingular p.1 p.2} := W.nonsingularPointEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_subtype, Nat.card_eq_fintype_card]
  refine ⟨Nat.succ_pos _, Nat.add_le_add_right ?_ 1⟩
  rw [card_filter, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _x : k, 2 := by
      refine sum_le_sum fun x _ => ?_
      rw [← card_filter]
      by_cases h : ∃ y, W.Nonsingular x y
      · obtain ⟨y, hy⟩ := h
        have hs : univ.filter (W.Nonsingular x) ⊆ ({y, W.negY x y} : Finset k) := by
          intro z hz
          rw [mem_insert, mem_singleton]
          exact Affine.Y_eq_of_X_eq (mem_filter.mp hz).2.1 hy.1 rfl
        apply (card_le_card hs).trans
        simpa only [card_singleton] using card_insert_le y {W.negY x y}
      · push Not at h
        simp [h]
    _ = _ := by simp [Nat.mul_comm]

variable [DecidableEq k]

/-- A point of order greater than the field size generates the full group. -/
theorem of_order (hm : Nat.card k < m) (W : WeierstrassCurve k) [W.IsElliptic]
    (P : W.toAffine.Point) (hP : addOrderOf P = m) : BinarySecant.PointAt k m m := by
  obtain ⟨hpos, hbound⟩ := card_bounds W.toAffine
  have hd : m ∣ Nat.card W.toAffine.Point := hP ▸ addOrderOf_dvd_natCard P
  exact ⟨W, inferInstance, Nat.eq_of_dvd_of_lt_two_mul hpos.ne' hd (by omega), P, hP⟩

variable [DecidableEq K]

/-- A point with coordinates in the image of the base field descends
along the injective map of point groups, with order unchanged. -/
theorem of_baseChange [Algebra k K] (hm : Nat.card k < m) (W : WeierstrassCurve k)
    (he : (W.baseChange K).IsElliptic) (x y : k)
    (h : (W.baseChange K).toAffine.Nonsingular (algebraMap k K x) (algebraMap k K y))
    (ho : addOrderOf (Affine.Point.some _ _ h) = m) : BinarySecant.PointAt k m m := by
  have hW : W.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero] at he ⊢
    change (W.map (algebraMap k K)).Δ ≠ 0 at he
    rwa [map_Δ, map_ne_zero_iff _ (algebraMap k K).injective] at he
  have hs := (W.toAffine.baseChange_nonsingular (Algebra.ofId k K).injective x y).mp h
  let P : W.toAffine.Point := .some x y hs
  let f := Affine.Point.baseChange k K (W' := W.toAffine)
  have hi : Function.Injective f :=
    Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId k K)
  exact of_order hm W P ((addOrderOf_injective _ hi P).symm.trans ho)

variable [CharP k 2] [CharP K 2] [IsAlgClosed K]

/-- The equation at the distinguished point determines the coefficient
which was changed by the shear. -/
theorem of_normal (hm : Nat.card k < m) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (u : K) (hu : u ≠ 0)
    (hB : W.a₆ ^ Nat.card k = W.a₆) (hU : u ^ Nat.card k = u)
    (h : W.toAffine.Nonsingular u 0) (ho : addOrderOf (Affine.Point.some _ _ h) = m) :
    BinarySecant.PointAt k m m := by
  have ha : W.a₂ = u + W.a₆/u^2 := by
    have hp := h.1
    simp [Affine.equation_iff, toAffine] at hp
    field_simp
    rw [← CharTwo.add_eq_zero]
    convert hp.symm using 1
    ring
  let _ := ZMod.algebra k 2
  let _ := ZMod.algebra K 2
  let f : k →ₐ[ZMod 2] K := IsAlgClosed.lift
  let _ := f.toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := BinaryHecke.Kloosterman.preimage (algebraMap k K)
    Nat.card_eq_fintype_card.symm hB
  obtain ⟨x, hx⟩ := BinaryHecke.Kloosterman.preimage (algebraMap k K)
    Nat.card_eq_fintype_card.symm hU
  let E : WeierstrassCurve k := ⟨1, x + b/x^2, 0, 0, b⟩
  have hE : W = E.baseChange K := by
    apply WeierstrassCurve.ext <;> simp [E, baseChange, WeierstrassCurve.map, ha, hb, hx]
  have hpoint : ∃ hs : W.toAffine.Nonsingular (algebraMap k K x) (algebraMap k K 0),
      addOrderOf (Affine.Point.some _ _ hs) = m := by
    rw [hx, map_zero]
    exact ⟨h, ho⟩
  rw [hE] at hpoint
  obtain ⟨hs, hs'⟩ := hpoint
  exact of_baseChange hm E (hE ▸ inferInstanceAs W.IsElliptic) x 0 hs hs'

end BinaryCM.Descend
