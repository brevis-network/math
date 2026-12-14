import BinaryCM.Path
import BinaryCM.Place
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Choose a pair of quadratic roots ordered by reduction at a place above two. -/

noncomputable section
namespace BinaryCM

open IsLocalRing

open Polynomial in
private theorem exists_quadratic_pair (R : ValuationSubring ℂ) (t q : R) :
    ∃ x y : R, x + y = t ∧ x * y = q := by
  let p := X ^ 2 + (C (-t) * X + C q)
  have hm : p.Monic := monic_X_pow_add degree_linear_lt
  have hd : p.degree ≠ 0 := by
    unfold p
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_linear_lt),
      degree_X_pow]
    norm_num
  obtain ⟨x, hx⟩ := exists_monic_root R hm hd
  simp only [p, eval_add, eval_pow, eval_mul, eval_C, eval_X] at hx
  refine ⟨x, t - x, by ring, ?_⟩
  linear_combination -hx

private theorem im_ne_zero_of_sum_mul {x y : ℂ} {t : ℤ} {e : ℕ}
    (hs : x + y = t) (hp : x * y = 2 ^ e) (hlt : t ^ 2 < (2 : ℤ) ^ e) :
    x.im ≠ 0 := by
  intro hx
  have hs' := congrArg Complex.re hs
  rw [Complex.add_re, Complex.intCast_re] at hs'
  have hp' := congrArg Complex.re hp
  rw [Complex.mul_re, hx, zero_mul, sub_zero, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hp'
  have h : (t : ℝ) ^ 2 < (2 : ℝ) ^ e := by exact_mod_cast hlt
  rw [← hs', ← hp'] at h
  nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.re + y.re)]

/-- The trace is odd and the norm vanishes in the residue field. Thus precisely
one root reduces to zero, and we choose it as the first root. -/
theorem exists_roots (R : ValuationSubring ℂ) [CharP (ResidueField R) 2]
    {t : ℤ} {e : ℕ} (he : 0 < e) (ht : Odd t) (hlt : t ^ 2 < (2 : ℤ) ^ e) :
    ∃ μ ν : R, Roots (μ : ℂ) (ν : ℂ) t e ∧ residue R μ = 0 ∧ residue R ν = 1 := by
  obtain ⟨x, y, hs, hp⟩ := exists_quadratic_pair R (t : R) (2 ^ e)
  have hs' : residue R x + residue R y = 1 := by
    rw [← map_add, hs, map_intCast]
    obtain ⟨k, hk⟩ := ht
    rw [hk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, CharTwo.two_eq_zero,
      zero_mul, zero_add]
  have hp' : residue R x * residue R y = 0 := by
    rw [← map_mul, hp, map_pow, map_ofNat, CharTwo.two_eq_zero, zero_pow he.ne']
  have hsc : (x : ℂ) + y = t := by
    change R.subtype x + R.subtype y = _
    rw [← map_add, hs, map_intCast]
  have hpc : (x : ℂ) * y = 2 ^ e := by
    change R.subtype x * R.subtype y = _
    rw [← map_mul, hp, map_pow, map_ofNat]
  rcases mul_eq_zero.mp hp' with hx | hy
  · rw [hx, zero_add] at hs'
    exact ⟨x, y, ⟨he, ht, hsc, hpc, im_ne_zero_of_sum_mul hsc hpc hlt⟩, hx, hs'⟩
  · rw [hy, add_zero] at hs'
    rw [add_comm] at hsc
    rw [mul_comm] at hpc
    exact ⟨y, x, ⟨he, ht, hsc, hpc, im_ne_zero_of_sum_mul hsc hpc hlt⟩, hy, hs'⟩

end BinaryCM
