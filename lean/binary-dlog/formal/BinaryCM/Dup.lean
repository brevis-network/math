import BinaryCM.Base
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Duplication on the projective x-line of the model y² + axy + y = x³. -/

noncomputable section
namespace BinaryCM

open Polynomial WeierstrassCurve.Affine

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

theorem dup_map (f : R →+* S) (a : R) (v : R × R) :
    Prod.map f f (dup a v) = dup (f a) (Prod.map f f v) := by
  simp [dup, map_ofNat]

theorem dup_smul (a c : R) (v : R × R) :
    dup a (c • v) = c^4 • dup a v := by
  ext <;> simp [dup] <;> ring

/-- The normalized polynomial pair underlying the homogeneous duplication map. -/
def dupPair (a : R) : Pair R :=
  ⟨X^4 - C a * X^2 - C 2 * X, C 4 * X^3 + C (a^2) * X^2 + C (2*a) * X + 1⟩

theorem dupPair_ev (a : R) (v : R × R) : (dupPair a).ev 4 v = dup a v := by
  ext <;> norm_num [dupPair, Pair.ev, homogen, Finset.sum_range_succ, coeff_X_pow,
    coeff_X, coeff_one, -map_pow, dup] <;> ring

theorem dupPair_good [Nontrivial R] (a : R) : (dupPair a).Good 4 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [dupPair]
  · monicity!
  · compute_degree!
  · compute_degree!
  · norm_num [coeff_X_pow, coeff_X, coeff_one, -map_pow]

end Ring

section Field

variable {K : Type*} [Field K] {a : K}

/-- At a common zero with nonzero coordinates the numerator forces the denominator
to become y²(ax + 3y)². Substitution then gives a³ = 27. -/
theorem dup_ne_zero (ha : a^3 ≠ 27) {v : K × K} (hv : v ≠ 0) : dup a v ≠ 0 := by
  obtain ⟨x, y⟩ := v
  intro h
  have hp := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  dsimp [dup] at hp hd
  have hx : x ≠ 0 := by
    intro h
    subst x
    simp at hd
    exact hv (by simp [hd])
  have hy : y ≠ 0 := by
    intro h
    subst y
    simp [hx] at hp
  have h₁ : x^3 - a*x*y^2 - 2*y^3 = 0 := by
    apply (mul_eq_zero.mp (show x * (x^3 - a*x*y^2 - 2*y^3) = 0 by
      linear_combination hp)).resolve_left hx
  have h₂ : y^2 * (a*x + 3*y)^2 = 0 := by
    linear_combination hd - 4*y*h₁
  have h₃ : a*x + 3*y = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h₂).resolve_left (pow_ne_zero 2 hy))
  have h₄ : x^3 + y^3 = 0 := by linear_combination h₁ + y^2*h₃
  have h₅ : (a*x)^3 = (-3*y)^3 := by rw [show a*x = -3*y by linear_combination h₃]
  apply ha
  apply mul_right_cancel₀ (pow_ne_zero 3 hy)
  linear_combination a^3*h₄ - h₅

theorem dupPair_free (ha : a^3 ≠ 27) : (dupPair a).Free 4 := by
  intro v hv
  rw [dupPair_ev]
  exact dup_ne_zero ha hv

theorem dup_ne_zero_of_charTwo [CharP K 2] (ha : a^3 ≠ 1) {v : K × K} (hv : v ≠ 0) :
    dup a v ≠ 0 := by
  have h₂ : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have h : (27 : K) = 1 := by linear_combination 13 * h₂
  exact dup_ne_zero (by rwa [h]) hv

/-- The tangent denominator is the difference between the ordinates of P and -P. -/
theorem dup_snd_eq_sq {x y : K} (h : (model a).toAffine.Equation x y) :
    (dup a (x, 1)).2 = (y - (model a).toAffine.negY x y)^2 := by
  rw [equation_iff] at h
  dsimp [dup, model, negY] at h ⊢
  linear_combination -4*h

variable [DecidableEq K] {P : (model a).toAffine.Point}

/-- A finite point doubles to infinity precisely over a zero of the denominator. -/
theorem dup_snd_eq_zero_iff (hP : P ≠ 0) :
    (dup a (xcoord P, 1)).2 = 0 ↔ (2 : ℕ) • P = 0 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    rw [xcoord, dup_snd_eq_sq h.1, sq_eq_zero_iff, sub_eq_zero,
      two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
    simp only [true_and]

/-- The finite doubling formula, with the tangent denominator cleared. -/
theorem dup_fst_eq (hP : P ≠ 0) (h₂ : (2 : ℕ) • P ≠ 0) :
    (dup a (xcoord P, 1)).1 = xcoord ((2 : ℕ) • P) * (dup a (xcoord P, 1)).2 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    rw [two_nsmul] at h₂ ⊢
    have hy : y ≠ (model a).toAffine.negY x y := fun e => h₂ (Point.add_self_of_Y_eq e)
    rw [Point.add_self_of_Y_ne hy, xcoord, xcoord, dup_snd_eq_sq h.1]
    let s := y - (model a).toAffine.negY x y
    let u := 3*x^2 - a*y
    let ℓ := (model a).toAffine.slope x x y y
    have hs : ℓ * s = u := by
      rw [show ℓ = u / s by simp [ℓ, slope_of_Y_ne rfl hy, u, s, model]]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
    calc
      _ = u^2 + a*u*s - 2*x*s^2 := by
        have he := (equation_iff ..).mp h.1
        dsimp [dup, u, s, model, negY] at he ⊢
        linear_combination (a^2 + 8*x)*he
      _ = _ := by
        change _ = (ℓ^2 + a*ℓ - 0 - x - x) * s^2
        rw [← hs]
        ring

end Field
end BinaryCM
