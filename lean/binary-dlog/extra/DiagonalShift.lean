import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Diagonal shifts over finite rings of odd characteristic

This file is independent of the discrete logarithm proof. It proves the
existence of the diagonal used for an offset leading minor. A shift is
one or two in every field quotient. Over a product ring these choices
can differ among components.
-/

namespace BinaryShift

variable {R : Type*} [CommRing R] [Finite R]

/-- Every element of a finite ring has an idempotent positive power. -/
theorem power_idempotent (x : R) :
    ∃ k : ℕ, 0 < k ∧ IsIdempotentElem (x ^ k) := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ x ^ i)
  have step : ∃ a r : ℕ, 0 < r ∧ x ^ (a + r) = x ^ a := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j-i, Nat.sub_pos_of_lt h, by rw [Nat.add_sub_of_le h.le]; exact he.symm⟩
    · exact ⟨j, i-j, Nat.sub_pos_of_lt h, by rw [Nat.add_sub_of_le h.le]; exact he⟩
  obtain ⟨a, r, hr, ha⟩ := step
  have rep (j : ℕ) : x ^ (a + j * r) = x ^ a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← add_assoc, pow_add, ih, ← pow_add, ha]
  let k := (a+1)*r
  have hk : a < k := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ hr)
  refine ⟨k, Nat.zero_lt_of_lt hk, ?_⟩
  change x ^ k * x ^ k = x ^ k
  have hp := rep (a+1)
  change x ^ (a+k) = x ^ a at hp
  rw [← pow_add, show k+k = (a+k)+(k-a) by omega, pow_add, hp, ← pow_add,
    Nat.add_sub_of_le hk.le]

/-- The binary choice can be expressed by an idempotent selector. -/
theorem scalar (h₂ : IsUnit (2 : R)) (x : R) :
    ∃ d : R, IsIdempotentElem (d-1) ∧ IsUnit d ∧ IsUnit (x+d) := by
  let t := x+1
  obtain ⟨k, hk, he⟩ := power_idempotent t
  let e := t^k
  let f := 1-e
  have hf : IsIdempotentElem f := he.one_sub
  have hee : e*e = e := he
  have hff : f*f = f := hf
  refine ⟨1+f, by simpa using hf, ?_, ?_⟩
  · apply isUnit_of_mul_isUnit_left (y := 2-f)
    rw [show (1+f)*(2-f) = 2 by linear_combination -hff]
    exact h₂
  rw [← add_assoc]
  apply IsLeftRegular.isUnit_of_finite
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro y hy
  change (t+f)*y = 0 at hy
  have hzero : e*f = 0 := by dsimp [f]; linear_combination -hee
  have het : t*(e*y) = 0 := by linear_combination e*hy - y*hzero
  have hey : e*y = 0 := by
    calc
      e*y = e*(e*y) := by rw [← mul_assoc, hee]
      _ = t^(k-1)*(t*(e*y)) := by
        rw [← mul_assoc (t^(k-1)), ← pow_succ, Nat.sub_add_cancel hk]
      _ = 0 := by rw [het, mul_zero]
  have ht : t*y = -y := by dsimp [f] at hy; linear_combination hy + hey
  have hpow (j : ℕ) : t^j*y = (-1 : R)^j*y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, mul_assoc, ht, mul_neg, ih]; ring
  have hu := (isUnit_one.neg : IsUnit (-1 : R)).pow k
  apply hu.mul_right_injective
  change (-1 : R)^k*y = (-1 : R)^k*0
  rw [mul_zero, ← hpow]
  exact hey

open Matrix

omit [Finite R] in
private theorem expand {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (d : Fin n → R)
    (x : R) :
    (A + diagonal (Fin.cons x d)).det =
      (A + diagonal (Fin.cons 0 d)).det +
        x * (A.submatrix Fin.succ Fin.succ + diagonal d).det := by
  let M (c : R) := A + diagonal (Fin.cons c d)
  have sub (j : Fin (n+1)) :
      (M x).submatrix Fin.succ j.succAbove = (M 0).submatrix Fin.succ j.succAbove := by
    ext u v
    simp [M, diagonal_apply]
  have tail : (M 0).submatrix Fin.succ Fin.succ =
      A.submatrix Fin.succ Fin.succ + diagonal d := by
    ext u v
    simp [M, diagonal_apply]
  change (M x).det = (M 0).det + _
  rw [det_succ_row_zero, det_succ_row_zero (M 0), Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [sub]
  rw [Fin.succAbove_zero, tail]
  simp [M, eq_comm (a := (0 : Fin (n+1)))]
  ring

/-- A matrix over a finite commutative ring where two is invertible
admits an invertible diagonal shift with invertible sum. -/
theorem diagonal_shift (h₂ : IsUnit (2 : R)) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∃ d : Fin n → R, (∀ i, IsIdempotentElem (d i - 1) ∧ IsUnit (d i)) ∧
      IsUnit (A + diagonal d) := by
  induction n with
  | zero =>
    exact ⟨0, fun i => Fin.elim0 i,
      (isUnit_iff_isUnit_det _).mpr (by rw [det_fin_zero]; exact isUnit_one)⟩
  | succ n ih =>
    obtain ⟨d, hd, hM⟩ := ih (A.submatrix Fin.succ Fin.succ)
    obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).mp hM
    let b := (A + diagonal (Fin.cons 0 d)).det
    obtain ⟨x, hx, ux, ax⟩ := scalar h₂ (b * ↑u⁻¹)
    refine ⟨Fin.cons x d, ?_, (isUnit_iff_isUnit_det _).mpr ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hx ux
      | succ j => simpa using hd j
    rw [expand, ← hu]
    have h := ax.mul u.isUnit
    rw [add_mul, mul_assoc, Units.inv_mul, mul_one] at h
    exact h

theorem odd_modulus {D n : ℕ} [NeZero D] (hD : Odd D)
    (A : Matrix (Fin n) (Fin n) (ZMod D)) :
    ∃ d : Fin n → ZMod D, (∀ i, IsIdempotentElem (d i - 1) ∧ IsUnit (d i)) ∧
      IsUnit (A + diagonal d) := by
  apply diagonal_shift
  simpa using (ZMod.isUnit_iff_coprime 2 D).mpr (Nat.coprime_two_left.mpr hD)

#print axioms odd_modulus

end BinaryShift
