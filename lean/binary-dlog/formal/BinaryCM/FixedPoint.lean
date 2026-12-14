import BinaryCM.Transfer
import BinaryCM.Place
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination

/-! An endomorphism with vanishing cotangent action has integral fixed points. -/
noncomputable section
namespace BinaryCM.Transfer

open Polynomial IsLocalRing
open scoped WeierstrassCurve.Affine

variable {K : Type*} [Field K] {R : ValuationSubring K}

theorem integral_x {n : ℕ} {h : R} {F : Pair R}
    (hF : F.Good n h) (hh : residue R h = 0)
    (u : K) (hu : (F.map R.subtype).p.eval u = u * (F.map R.subtype).d.eval u) :
    u ∈ R := by
  obtain ⟨hm,hp,hd,hc⟩ := hF
  have hunit : IsUnit (1-h) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, map_one, hh, sub_zero]
    exact one_ne_zero
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hunit
  let P := C w * (F.p - X * F.d)
  have hd' : (X * F.d).natDegree ≤ n := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  have hpn : P.natDegree ≤ n := by
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le ..).trans (max_le hp.le hd'))
  have hcoeff : (X * F.d).coeff n = h := by
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt hd
    rw [← Nat.sub_add_cancel hn, coeff_X_mul, hc]
  have hmon : P.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one n hpn
    have h1 := hm.coeff_natDegree
    rw [hp] at h1
    dsimp only [P]
    rw [coeff_C_mul, coeff_sub, hcoeff, h1, mul_comm, hw]
  have hint : IsIntegral R u := by
    refine ⟨P,hmon,?_⟩
    change (aeval u) (C w * (F.p - X * F.d)) = 0
    have hf : (aeval u) F.p = u * (aeval u) F.d := by
      rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
      exact hu
    rw [map_mul, map_sub, map_mul, aeval_X, hf, sub_self, mul_zero]
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  rw [← hx]
  exact x.property

theorem integral_y {a u : R} {v : K}
    (hv : v^2 + (a:K) * u * v + v = (u:K)^3) : v ∈ R := by
  let f : R[X] := X^2 + (C (a*u+1) * X - C (u^3))
  have hdeg : (C (a*u+1)*X - C (u^3)).natDegree < 2 := by
    apply (natDegree_sub_le ..).trans_lt
    rw [max_lt_iff, natDegree_C]
    refine ⟨(natDegree_C_mul_le ..).trans_lt ?_, by decide⟩
    rw [natDegree_X]; decide
  have hf : f.Monic := monic_X_pow_add (degree_lt_degree (by
    rw [natDegree_X_pow]; exact hdeg) |>.trans_eq (degree_X_pow _))
  have hint : IsIntegral R v := by
    refine ⟨f,hf,?_⟩
    change (aeval v) (X^2 + (C (a*u+1) * X - C (u^3))) = 0
    rw [map_add, map_pow, map_sub, map_mul, aeval_X, aeval_C, aeval_C,
      map_add, map_mul, map_one, map_pow]
    change v^2 + (((a:K)*u + 1)*v - (u:K)^3) = 0
    linear_combination hv
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  rw [← hy]
  exact y.property

theorem integral_xy [DecidableEq K] {a h : R} {n : ℕ} {F : Pair R}
    (hF : F.Good n h) (hh : residue R h = 0)
    (P : (model (a:K)).toAffine.Point) (hne : P ≠ 0)
    (hu : (F.map R.subtype).p.eval (xcoord P) =
          xcoord P * (F.map R.subtype).d.eval (xcoord P)) :
    xcoord P ∈ R ∧ ycoord P ∈ R := by
  have hx := integral_x hF hh _ hu
  refine ⟨hx, integral_y (a := a) (u := ⟨xcoord P, hx⟩) ?_⟩
  cases P with
  | zero => exact (hne rfl).elim
  | some x y he =>
    simpa [model, xcoord, ycoord] using
      (WeierstrassCurve.Affine.equation_iff ..).mp he.1

end BinaryCM.Transfer

