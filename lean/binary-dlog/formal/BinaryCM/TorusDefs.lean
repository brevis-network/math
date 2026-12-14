import BinaryCM.Periods
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The short Weierstrass model of a complex period lattice. -/

noncomputable section

namespace BinaryCM

open WeierstrassCurve

variable (L : PeriodPair)

/-- The short model with coordinates `℘` and `℘' / 2`. -/
def short : WeierstrassCurve ℂ := ⟨0, 0, 0, A L, B L⟩

lemma short_Δ : (short L).Δ = -16 * (4 * A L ^ 3 + 27 * B L ^ 2) := by
  simp only [short, Δ, b₂, b₄, b₆, b₈]
  ring

lemma short_c₄ : (short L).c₄ = -48 * A L := by
  simp only [short, c₄, b₂, b₄]
  ring

lemma short_equation_iff (u v : ℂ) :
    (short L).toAffine.Equation u v ↔ v ^ 2 = u ^ 3 + A L * u + B L := by
  simp [Affine.equation_iff, short, toAffine]

lemma short_equation {z : ℂ} (hz : z ∉ L.lattice) :
    (short L).toAffine.Equation (x L z) (y L z) := by
  rw [short_equation_iff]
  unfold x y A B
  linear_combination L.derivWeierstrassP_sq z hz / 4

lemma half_y_zero {z : ℂ} (h2 : 2 * z ∈ L.lattice) : y L z = 0 := by
  have he := L.derivWeierstrassP_add_coe (-z) ⟨2 * z, h2⟩
  change L.derivWeierstrassP (-z + 2 * z) = L.derivWeierstrassP (-z) at he
  rw [show -z + 2 * z = z by ring, L.derivWeierstrassP_neg,
    CharZero.eq_neg_self_iff] at he
  rw [y, he, zero_div]

lemma half_root {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    x L z ^ 3 + A L * x L z + B L = 0 := by
  rw [← (short_equation_iff L _ _).mp (short_equation L hz), half_y_zero L h2]
  norm_num

variable [(short L).IsElliptic]

lemma short_nonsingular {z : ℂ} (hz : z ∉ L.lattice) :
    (short L).toAffine.Nonsingular (x L z) (y L z) :=
  Affine.equation_iff_nonsingular.mp (short_equation L hz)

lemma half_root_simple {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    3 * x L z ^ 2 + A L ≠ 0 := by
  have h := ((Affine.nonsingular_iff ..).mp (short_nonsingular L hz)).2
  simpa [toAffine, short, half_y_zero L h2, ne_comm] using h

lemma short_discr_ne_zero : 4 * A L ^ 3 + 27 * B L ^ 2 ≠ 0 := by
  have h := (short L).isUnit_Δ.ne_zero
  rw [short_Δ] at h
  exact right_ne_zero_of_mul h

lemma short_j : (short L).j = 1728 * (4 * A L ^ 3) / (4 * A L ^ 3 + 27 * B L ^ 2) := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', short_c₄, short_Δ]
  field_simp [short_discr_ne_zero L]
  ring

end BinaryCM
