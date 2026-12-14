import BinaryHermite.Square
import BinaryHermite.SquareBasic

/-!
# The square-modulus parameter at the actual stripping threshold

The bound 2q supplies the units in the Newton formula. The integer
index congruence supplies the exact unit multiplying L.
-/

namespace BinaryHermite.Square

variable {n a q d : ℕ} (P : Square n a q d)
include P

theorem sqrt_coprime : Nat.Coprime (2^a) (remaining n q) := by
  have hs : 2^a ≤ q := by
    rw [← P.sqrt_sq]
    exact Nat.le_self_pow (by decide) _
  exact P.small_coprime (Nat.pow_pos (by decide)) (by omega)

theorem degree_coprime : Nat.Coprime d (remaining n q) :=
  P.small_coprime P.N_pos (by have := P.d_le; omega)

theorem sub_unit_reduced : IsUnit ((q:ZMod (remaining n q))-1) := by
  simpa only [map_sub, map_natCast, map_one] using P.unit_q_sub.map (reduce (remaining n q))

theorem add_unit_reduced : IsUnit ((q:ZMod (remaining n q))+1) := by
  simpa only [map_add, map_natCast, map_one] using P.unit_q_add.map (reduce (remaining n q))

/-- The lifted scalar and all the unit assertions for the square ring. -/
def lift (P : Square n a q d) : Lift (remaining n q) d (2^a) q :=
  construct P.remaining_pos P.N_pos (Nat.pow_pos (by decide)) P.sqrt_sq
    (P.small_coprime (by decide : 0 < 2) (by have := P.q_pos; omega))
    P.degree_coprime P.sqrt_coprime P.sqrt_dvd P.sqrt_index
    P.sub_unit_reduced P.add_unit_reduced

theorem lift_val : P.lift.u.val = root (remaining n q) d (2^a) := rfl

theorem lift_reduce : reduce (remaining n q) P.lift.u.val = (2:ZMod (remaining n q))^a := by
  rw [P.lift.red, Nat.cast_pow, Nat.cast_two]

theorem lift_square : reduce (remaining n q) (P.lift.u.val^2) = (q:ZMod (remaining n q)) :=
  P.lift.reduced_square P.sqrt_sq

theorem lift_unique (u : (ZMod ((remaining n q)^2))ˣ) (hperiod : u^d = 1)
    (hred : reduce (remaining n q) u.val = (2:ZMod (remaining n q))^a) :
    u = P.lift.u := by
  apply Units.ext
  refine unique_root P.remaining_pos P.degree_coprime P.sqrt_coprime ?_ ?_ ?_ P.lift.red
  · rw [← Units.val_pow_eq_pow_val, hperiod, Units.val_one]
  · rw [← Units.val_pow_eq_pow_val, P.lift.period, Units.val_one]
  · rw [hred, Nat.cast_pow, Nat.cast_two]

/-- The first-order difference from the original square root is L
times a unit as well. -/
theorem root_difference :
    ∃ v : ZMod ((remaining n q)^2), IsUnit v ∧
      (2:ZMod ((remaining n q)^2))^a-P.lift.u.val =
        (remaining n q:ZMod ((remaining n q)^2))*v := by
  refine ⟨_, coefficient_unit P.degree_coprime P.sqrt_coprime P.sqrt_index, ?_⟩
  rw [P.lift_val, root, Nat.cast_pow, Nat.cast_two, sub_sub_cancel]

end BinaryHermite.Square
