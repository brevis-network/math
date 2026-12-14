import BinarySecant.Biased
import BinarySecant.RatioReport
import BinarySecant.Reindex

/-!
# From the single-pencil matrix to an order and a discrete logarithm

Only active scalar coordinates are read. The verification uses ratios,
so it absorbs the common additive offset in those coordinates. The
soundness proof is independent of the comparison and existence proofs.
-/

namespace BinarySecant.Result

open BinaryCircle BinaryHecke BinaryHermite BinaryKummer
open BinaryHermite.Square (remaining)

variable {K J E k G : Type*} [Field K] [Field J] [AddCommGroup E] [Field k]
  [DecidableEq K] [DecidableEq J] [DecidableEq E] [DecidableEq k]
  {d s n a : ℕ} (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
  (D : Elliptic.Data (s*s) d E K) (B : Layout n D J)
  (A c : K) (mk : K → K → E) (e : k →+* K) (base : k ≃ Fin (s*s))
  (ι : J →+* K) (enc : J ≃ Fin ((s*s)^2))

/-- The odd-index projection of the cached homogeneous solve. -/
def samples : K → ZMod (remaining n (s*s)) :=
  Sample.withBias D B.plan.data B.plan.map index B.plan.scalar B.plan.quadratic
    B.plan.projective B.plan.pair (activeList B.plan.scalar) A c mk ι enc

/-- The public algorithm first checks the proposed table. -/
def report (x y : K) : Option Report :=
  (RatioReport.report sz P D A c e base (samples D B A c mk ι enc) x y).1

variable [CharP K 2] [Fintype K] [Field G] [Fintype G]
  (hK : Fintype.card K=(s*s)^d) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
  (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hK hA hc hG hx hy

/-- Every accepted output carries the true period and either the
least exponent or a nonmembership certificate. -/
theorem sound (r : Report)
    (hr : report sz P D B A c mk e base ι enc (f x) (f y) = some r) :
    Report.Valid x y r :=
  RatioReport.sound sz P D hA hc e base (samples D B A c mk ι enc) hK hG f x y hx hy r hr

theorem complete [Fintype J] (model : Anti.Ordinary D A c)
    (hmk : Finish.Represents D A c mk) (cover : B.plan.Covers) (H : Relations B.plan) :
    ∃ r, report sz P D B A c mk e base ι enc (f x) (f y) = some r ∧ Report.Valid x y r := by
  obtain ⟨W⟩ := P.projection_exists hK
  apply RatioReport.complete sz P D hA hc e base (samples D B A c mk ι enc) hK hG f x y hx hy W
  exact Sample.withBias_shifted sz P D model hK hA hc hmk e ι base enc W index
    B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair (activeList B.plan.scalar)
    cover.scalar cover.quadratic cover.projective cover.pair (activeList_covers cover.scalar)
    H.neg H.cover (fun _ => H.reference W) (fun _ => H.crosses)

end BinarySecant.Result
