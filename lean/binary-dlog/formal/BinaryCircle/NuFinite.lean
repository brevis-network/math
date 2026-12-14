import BinaryCircle.NuCount
import BinaryHermite.SquarePoints

/-!
# Finite sizes for the point groups used in the circle calculation

The coordinate bound is instantiated on the actual quadratic subgroup
of the ordinary curve over an arbitrary extension. These are explicit
theorems, so no new global instances for subgroups are introduced.
-/

namespace BinaryCircle.Nu

open BinaryHecke.Model BinaryHermite.Square

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP K 2] (A C : k)

noncomputable def model : Coordinates (geometry (π K A C)) (Fintype.card k) K :=
  modelCoordinates (geometry (π K A C)) (Gamma (π K A C)).subtype
    Subtype.val_injective rfl (fun _ => Or.inr rfl)

theorem finite_gamma : Finite (Gamma (π K A C)) :=
  (model (K:=K) A C).finite_total Fintype.one_lt_card

theorem finite_T : Finite (T (π K A C)) :=
  (model (K:=K) A C).finite_base Fintype.one_lt_card

theorem finite_G : Finite (G (π K A C)) := by
  let : Finite (Gamma (π K A C)) := finite_gamma A C
  exact Finite.of_injective (inclG (π K A C))
    (fun _ _ h => Subtype.ext (congrArg (fun v : Gamma (π K A C) => v.val) h))

theorem gamma_bound : Nat.card (Gamma (π K A C)) ≤ 2*(Fintype.card k)^2 :=
  (model (K:=K) A C).total_bound Fintype.one_lt_card

theorem T_bound : Nat.card (T (π K A C)) ≤ 2*Fintype.card k := by
  let : Finite (T (π K A C)) := finite_T A C
  let : Fintype (T (π K A C)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (model (K:=K) A C).fixed_bound Fintype.one_lt_card

theorem G_bound : Nat.card (G (π K A C)) ≤ 2*Fintype.card k := by
  let : Finite (Gamma (π K A C)) := finite_gamma A C
  let : Fintype (Gamma (π K A C)) := Fintype.ofFinite _
  rw [← ker_card]
  exact (model (K:=K) A C).anti_bound Fintype.one_lt_card

end BinaryCircle.Nu
