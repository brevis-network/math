import BinaryCM.Cycle
import BinaryCM.GoodModelChange
import BinaryCM.Place
import BinaryCM.TorusDefs
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# An integral model with good reduction at two

The equation for the parameter is monic of degree twelve. Its reduction
excludes the singular parameters, even if the reduced j-invariant vanishes.
-/

noncomputable section
namespace BinaryCM

open WeierstrassCurve IsLocalRing Polynomial

namespace GoodModel

lemma discr {K : Type*} [CommRing K] (a : K) : (model a).Δ = a^3 - 27 := by
  simp only [model, Δ, b₂, b₄, b₆, b₈]
  ring

lemma c4 {K : Type*} [CommRing K] (a : K) : (model a).c₄ = a * (a^3 - 24) := by
  simp only [model, c₄, b₂, b₄]
  ring

lemma j_eq {K : Type*} [Field K] (a : K) [(model a).IsElliptic] :
    (model a).j = a^3 * (a^3 - 24)^3 / (a^3 - 27) := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', c4, discr, inv_mul_eq_div, mul_pow]

variable (R : ValuationSubring ℂ)

private lemma parameter (J : R) :
    ∃ a : R, a^3 * (a^3 - 24)^3 = J * (a^3 - 27) := by
  let p : R[X] := X^3 * (X^3 - C 24)^3
  let q : R[X] := C J * (X^3 - C 27)
  have hp : p.Monic := (monic_X_pow 3).mul ((monic_X_pow_sub_C _ (by decide : 3 ≠ 0)).pow 3)
  have hd : p.natDegree = 12 := by
    unfold p
    rw [natDegree_mul (monic_X_pow 3).ne_zero
      ((monic_X_pow_sub_C _ (by decide : 3 ≠ 0)).pow 3).ne_zero,
      natDegree_pow, natDegree_pow, natDegree_X, natDegree_X_pow_sub_C]
  have hlt : q.degree < p.degree := by
    apply degree_lt_degree
    rw [hd]
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow_sub_C]; decide)
  have hn : (p - q).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt hlt]
    exact degree_ne_of_natDegree_ne (n := 0) (by rw [hd]; decide)
  obtain ⟨a, ha⟩ := exists_monic_root R (hp.sub_of_left hlt) hn
  refine ⟨a, ?_⟩
  simpa only [p, q, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_eq_zero] using ha

variable [CharP (ResidueField R) 2]

private lemma residue_27 : (27 : ResidueField R) = 1 := by
  linear_combination 13 * CharP.cast_eq_zero (ResidueField R) 2

private lemma good_reduction {a J : R} (h : a^3 * (a^3 - 24)^3 = J * (a^3 - 27)) :
    (residue R a)^3 ≠ 1 := by
  have h24 : (24 : ResidueField R) = 0 := by
    linear_combination 12 * CharP.cast_eq_zero (ResidueField R) 2
  have hr := congrArg (residue R) h
  intro ha
  simp only [map_mul, map_pow, map_sub, map_ofNat, ha, h24, residue_27,
    sub_zero, one_pow, one_mul, sub_self, mul_zero] at hr
  exact one_ne_zero hr

/-- The integral equation is smooth over the valuation ring itself. -/
lemma integral_model (J : R) :
    ∃ a : R, (residue R a)^3 ≠ 1 ∧ (model a).IsElliptic ∧
      a^3 * (a^3 - 24)^3 = J * (a^3 - 27) := by
  obtain ⟨a, ha⟩ := parameter R J
  have hr := good_reduction R ha
  refine ⟨a, hr, ?_, ha⟩
  rw [isElliptic_iff, discr, ← residue_ne_zero_iff_isUnit, map_sub, map_pow, map_ofNat,
    residue_27, sub_ne_zero]
  exact hr

/-- The coordinate change realizing equality of j-invariants is additive. -/
lemma same_j (W U : WeierstrassCurve ℂ) [W.IsElliptic] [U.IsElliptic]
    (he : W.j = U.j) :
    ∃ (φ : U.toAffine.Point ≃+ W.toAffine.Point) (l b : ℂ),
      l ≠ 0 ∧ ∀ P, P ≠ 0 → xcoord (φ P) = l * xcoord P + b := by
  obtain ⟨V, hV⟩ := exists_variableChange_of_j_eq W U he
  subst U
  exact ⟨Change.equiv W V, (V.u : ℂ)^2, V.r, pow_ne_zero _ V.u.ne_zero,
    Change.equiv_xcoord W V⟩

end GoodModel

/-- An integral parameter, smooth special fibre, and an additive equivalence
from the original short model whose x-coordinate is affine with nonzero slope. -/
theorem goodModel (R : ValuationSubring ℂ) [CharP (ResidueField R) 2]
    (L : PeriodPair) [(short L).IsElliptic] (hj : sj L ∈ R) :
    ∃ a : R, (a : ℂ)^3 - 27 ≠ 0 ∧ (residue R a)^3 ≠ 1 ∧
      ∃ _ : (model (a : ℂ)).IsElliptic, (model (a : ℂ)).j = (short L).j ∧
        ∃ (φ : (short L).toAffine.Point ≃+ (model (a : ℂ)).toAffine.Point) (l b : ℂ),
          l ≠ 0 ∧ ∀ P, P ≠ 0 → xcoord (φ P) = l * xcoord P + b := by
  obtain ⟨a, hr, hE, ha⟩ := GoodModel.integral_model R ⟨sj L, hj⟩
  have hd : (a : ℂ)^3 - 27 ≠ 0 := by
    have hu := (model a).isUnit_Δ.map R.subtype
    rw [GoodModel.discr, map_sub, map_pow, map_ofNat] at hu
    exact hu.ne_zero
  have he : (model (a : ℂ)).IsElliptic := by
    rwa [isElliptic_iff, GoodModel.discr, isUnit_iff_ne_zero]
  have hje : (model (a : ℂ)).j = (short L).j := by
    rw [GoodModel.j_eq, short_j, div_eq_iff hd]
    have hh := congrArg R.subtype ha
    simp only [map_mul, map_pow, map_sub, map_ofNat] at hh
    exact hh
  exact ⟨a, hd, hr, he, hje, GoodModel.same_j _ _ hje⟩

end BinaryCM
