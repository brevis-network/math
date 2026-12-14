import BinaryCircle.FiniteRows

/-!
# The finite point groups used by the computed layout

Replacing the tested Frobenius by the arithmetic Frobenius gives the
same layout. The proof transports all the lists and maps at once, so
computations on the two subgroups can use the ordinary point encoding.
-/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHermite

variable {k K J : Type} [Field k] [Field K] [Field J]
  [Algebra k K] [Algebra k J] [DecidableEq k] [DecidableEq K] [DecidableEq J]
  [CharP k 2] [CharP J 2] [Fintype k] [Fintype J]
  {A C : k} {q d a n : ℕ}

theorem layout_eq (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (D : Elliptic.Data q d (Point K A C) K) (hc : C ≠ 0) (sq : Square n a q d) :
    FinitePlan.layout base enc ι D hc sq =
      FinitePlan.geometricLayout base enc ι D hc
        ((Fintype.card_congr base).trans (Fintype.card_fin _))
        ((Fintype.card_congr enc).trans (Fintype.card_fin _)) sq
        (FinitePlan.coefficient base D) :=
  FinitePlan.layoutAt_eq base enc ι D hc _ _ sq _

end BinaryPT
