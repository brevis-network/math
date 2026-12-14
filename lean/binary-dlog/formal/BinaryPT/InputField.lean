import BinaryPT.Branches
import BinaryPT.Vector
import BinaryPT.SmoothSplit

/-!
# Arithmetic of the supplied binary quotient

A legal request contains the coefficients of the modulus and the
two input elements. Their tree codes agree with the codes for the
vector implementation of the quotient.
-/

namespace BinaryPT.Task

theorem base_value : P word Task.x := base

theorem target_value : P word Task.y := target

theorem field : PField word Task.G :=
  (PField.zmodTwo word).extensionOfCoeffs Task.M modulus
    (P.const word (Fintype.card (ZMod 2)))

theorem cardinal (i : Task) : Fintype.card i.G = 2^i.n :=
  Nat.card_eq_fintype_card.symm.trans i.card

theorem remaining : P standardWord (fun i => i.val.L) := standard_params.remaining

theorem input_power (i : Task) {K : Type} [Field K] (f : i.G →+* K)
    (x : i.G) (hx : x ≠ 0) : f x ^ (2^i.n-1) = 1 := by
  rw [← map_pow, ← cardinal i, FiniteField.pow_card_sub_one_eq_one _ hx, map_one]

end BinaryPT.Task
