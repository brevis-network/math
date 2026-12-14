import BinarySecant.NormPencil

/-!
# Closed form of the single-pencil self-pairing

The identity here is independent of the unit-factor argument. Its
right side uses only the integer data and is directly checkable in
the square modulus before constructing a character.
-/

namespace BinarySecant.Norm

open BinaryHermite BinaryHermite.Square BinaryCircle BinaryHecke.Old

section Nilpotent

variable {R : Type*} [CommRing R] {d : ℕ}

/-- A first-order expansion around a root of unity, including the
coefficient of the nilpotent perturbation. -/
theorem power_correction (x : R) (u : Rˣ) (hd : 0 < d) (hu : u^d = 1)
    (nil : (x-u.val)^2 = 0) :
    x^d - 1 = (d:R) * (u⁻¹).val * (x-u.val) := by
  have hprev : u.val^(d-1) = (u⁻¹).val := by
    apply u.isUnit.mul_left_cancel
    rw [← pow_succ', Nat.sub_add_cancel hd, ← Units.val_pow_eq_pow_val,
      hu, Units.val_one, Units.mul_inv]
  have e := pow_sub_nil u.val (u.val-x) (by rw [← neg_sub x, neg_sq, nil]) d
  rw [sub_sub_cancel, hprev, ← Units.val_pow_eq_pow_val, hu, Units.val_one] at e
  rw [e]
  ring

/-- Both factors of the level discrepancy admit an integer expression
without any inverse of d. -/
theorem discrepancy (x : R) (u : Rˣ) (hd : 0 < d) (hu : u^d = 1)
    (nil : (x-u.val)^2 = 0) :
    (d:R)*(x^2-u.val^2)*(x^2-(u⁻¹).val^2) = 2*((x^2)^2-1)*(x^d-1) := by
  have factor : x^2-u.val^2 = 2*u.val*(x-u.val) := by
    calc
      _ = 2*u.val*(x-u.val)+(x-u.val)^2 := by ring
      _ = _ := by rw [nil, add_zero]
  have first : (d:R)*(x^2-u.val^2) = 2*u.val^2*(x^d-1) := by
    rw [factor, power_correction x u hd hu nil]
    calc
      _ = 2*(u.val*(u⁻¹).val)*u.val*(d:R)*(x-u.val) := by rw [Units.mul_inv]; ring
      _ = _ := by ring
  have correction : x^2*(x^d-1) = u.val^2*(x^d-1) := by
    rw [← sub_eq_zero, ← sub_mul, factor, power_correction x u hd hu nil]
    calc
      _ = 2*u.val*(d:R)*(u⁻¹).val*(x-u.val)^2 := by ring
      _ = 0 := by rw [nil,mul_zero]
  calc
    _ = 2*(x^2*(u.val^2*(x^d-1)) - (u.val*(u⁻¹).val)^2*(x^d-1)) := by rw [first]; ring
    _ = _ := by rw [← correction, Units.mul_inv]; ring

end Nilpotent

variable {n a q d : ℕ} (s : Square n a q d)
local notation "Z" => ZMod ((remaining n q)^2)

/-- The two factors from the Newton lift simplify over the square modulus. -/
theorem square_discrepancy :
    (d:Z)*((q:Z)-s.lift.u.val^2)*((q:Z)-(s.lift.u⁻¹).val^2) =
       2*((q:Z)^2-1)*(((2:Z)^a)^d-1) := by
  obtain ⟨v,_,hv⟩ := s.root_difference
  have nil : ((2:Z)^a-s.lift.u.val)^2 = 0 := by
    rw [hv, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have qeq : ((2:Z)^a)^2 = (q:Z) := by
    rw [← s.sqrt_sq,Nat.cast_pow,Nat.cast_pow,Nat.cast_two]
  have e := discrepancy ((2:Z)^a) s.lift.u s.N_pos s.lift.period nil
  rw [qeq] at e
  exact e

/-- Closed formula after canceling q+1, which is a unit. -/
theorem closed {m x : Z} (he : ((q:Z)+1)*x =
    2*m*((q:Z)-s.lift.u.val^2)*((q:Z)-(s.lift.u⁻¹).val^2)) :
    (d:Z)*x = 4*m*((q:Z)-1)*(((2:Z)^a)^d-1) := by
  apply s.unit_q_add.mul_left_cancel
  rw [mul_left_comm, he]
  calc
    _ = 2*m*((d:Z)*((q:Z)-s.lift.u.val^2)*((q:Z)-(s.lift.u⁻¹).val^2)) := by ring
    _ = _ := by rw [square_discrepancy s]; ring

theorem closed_pencil {T Γ X I : Type*} [AddCommGroup T] [AddCommGroup Γ]
    {D : Data T Γ X I (ZMod (remaining n q))} (P : Pencil D)
    [Fintype (Trace D)] [Fintype I] [DecidableEq I]
    (C : Raised s P) (h : Zˣ) (hh : h.val = (q:Z)+1) (card : Fintype.card I = q+1)
    (onto : Function.Surjective D.tr) :
    (d:Z)*weighted (weight h (special P))
      (height h (special P) (push P C.χ)) (height h (special P) (push P C.χ)) =
      4*(Nat.card D.tr.ker:Z)*((q:Z)-1)*(((2:Z)^a)^d-1) := by
  have e := closed s (for_pencil s P C h hh card).1
  rw [trace_card D onto] at e
  exact e

end BinarySecant.Norm
