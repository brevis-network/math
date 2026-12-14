import BinarySecant.Result
import BinarySecant.Comparison
import BinaryCircle.WeightConcrete
import BinaryCircle.FieldsExist

/-!
# The single-pencil solver after the field tower is fixed

For every prepared curve the two geometric inputs of the matrix theorem
are proved on its base change to the algebraic closure. Their consequences
descend to the computed finite matrix. Nonfailure of the curve search
requires just one ordinary curve with the specified order and a point
of order d. The last theorem gives the standard cyclic-trace criterion.
-/

namespace BinarySecant

open BinaryCircle BinaryHecke BinaryHermite
open BinaryHermite.Square (remaining)
open BinaryHecke.BinaryRoots (Coordinates)

section Tower

variable {k K J : Type} [Field k] [Field K] [Field J]
    [CharP k 2] [CharP K 2] [CharP J 2] [Algebra k K] [Algebra k J] [Algebra J K]
    [IsScalarTower k J K] [Fintype k] [Fintype J]
    [DecidableEq k] [DecidableEq J] [DecidableEq K]
    {d s a n : ℕ} (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (base : k ≃ Fin (s*s)) (enc : J ≃ Fin ((s*s)^2))

/-- The only curve existence condition used by the algorithm. -/
def Feasible (k : Type*) [Field k] [Fintype k] [DecidableEq k] (d q : ℕ) : Prop :=
  ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = Parameters.order d q ∧
    ∃ Q : Model.Point k A c, addOrderOf Q = d

include sz base in
theorem feasible_of_traces (t : Model.RealizesCyclicTraces k) : Feasible k d (s*s) :=
  Parameters.ordinary sz t ((Fintype.card_congr base).trans (Fintype.card_fin _))

/-- Output of the explicit coefficient and Lang-point searches. -/
abbrev Bundle (k K : Type) [Field k] [Field K] [Algebra k K] [CharP k 2]
    [Fintype k] [DecidableEq k] [DecidableEq K] (s d : ℕ) :=
  CurveSearch.Prepared k K (s*s) d (Parameters.order d (s*s))

namespace Prepared

variable (B : Bundle k K s d)

/-- The circle solver uses just the finite field operations, two label
lists, the selected curve and its two points. -/
def report (x y : K) : Option Report :=
  Result.report sz P B.D (FinitePlan.layout base enc (algebraMap J K) B.D B.hc P)
    (algebraMap k K B.A) (algebraMap k K B.c) (Model.mk B.A B.hc) (algebraMap k K)
    base (algebraMap J K) enc x y

variable [Fintype K] (hK : Fintype.card K=(s*s)^d)
  (hd : 4 < d) (hL : 1 < remaining n (s*s))

include sz hK hd hL in
/-- The actual prepared bundle needs no further input about divisors,
rational matrix classes or their images. -/
theorem relations : Relations (FinitePlan.layout base enc (algebraMap J K) B.D B.hc P).plan := by
  classical
  let L := AlgebraicClosure K
  let ι := algebraMap J K
  have he (z) : algebraMap K L (ι z) = algebraMap J L z :=
    (IsScalarTower.algebraMap_apply J K L z).symm
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  obtain ⟨S⟩ := Nu.extend_model (L:=L) B.D B.hc hk (by omega) P.N_eq B.frob B.coord
  exact S.secant_relations P base enc ι he B.hc sz rfl B.card hL
    (S.weighted_sections P base B.hc hd enc ι he hK)

variable {G : Type*} [Field G] [Fintype G] (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hG hx hy hK

omit [IsScalarTower k J K] in
theorem sound (r : Report) (hr : report sz P base enc B (f x) (f y) = some r) :
    Report.Valid x y r :=
  Result.sound sz P B.D (FinitePlan.layout base enc (algebraMap J K) B.D B.hc P)
    _ _ (Model.mk B.A B.hc) (algebraMap k K) base (algebraMap J K) enc hK B.hA B.hC
    hG f x y hx hy r hr

include hd hL in
theorem complete :
    ∃ r, report sz P base enc B (f x) (f y) = some r ∧ Report.Valid x y r :=
  Result.complete sz P B.D (FinitePlan.layout base enc (algebraMap J K) B.D B.hc P)
    _ _ (Model.mk B.A B.hc) (algebraMap k K) base (algebraMap J K) enc hK B.hA B.hC
    hG f x y hx hy B.model B.hmk (FinitePlan.covers base enc (algebraMap J K) B.D B.hc P)
    (relations sz P base enc B hK hd hL)

end Prepared

variable (basis : Coordinates K ((s*s).log2*d)) (hd : 4 < d)

def runTower (x y : K) : Option Report :=
  (prepareCurve base basis (by omega : 2 < d)).bind fun B =>
    Prepared.report sz P base enc B x y

variable [Fintype K] {G : Type*} [Field G] [Fintype G]
  (hK : Fintype.card K=(s*s)^d) (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hK hG hx hy

omit [IsScalarTower k J K] in
theorem runTower_sound (r : Report) (hr : runTower sz P base enc basis hd (f x) (f y) = some r) :
    Report.Valid x y r := by
  obtain ⟨B,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  exact Prepared.sound sz P base enc B hK hG f x y hx hy r hr

theorem runTower_complete (hL : 1 < remaining n (s*s)) (t : Feasible k d (s*s)) :
    ∃ r, runTower sz P base enc basis hd (f x) (f y) = some r ∧ Report.Valid x y r := by
  obtain ⟨B,hB⟩ := BinaryTwo.Prepare.success base basis (by omega : 2 < d) hK
    (by rw [pow_mul,← sz.q_power,hK]) t
  obtain ⟨r,hr,hv⟩ := Prepared.complete sz P base enc B hK hd hL hG f x y hx hy
  exact ⟨r,Option.bind_eq_some_iff.mpr ⟨B,hB,hr⟩,hv⟩

end Tower
end BinarySecant
