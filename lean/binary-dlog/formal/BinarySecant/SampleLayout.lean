import BinarySecant.SampleCost
import BinarySecant.Result
import BinaryCircle.LayoutBudget

/-!
# Sample preparation and downstream power counts for the ratio report

The instrumented calculation returns the same report, the cost of
assembling the scaled samples from the selected column, and the
existing count of powers and Bézout products. The linear solve,
interpolation and setup of the geometric maps have separate budgets.
-/

namespace BinarySecant.Result

open BinaryCircle BinaryHecke BinaryHermite
open BinaryHermite.Family (points points_length)

variable {K J E k : Type*} [Field K] [Field J] [AddCommGroup E] [Field k]
  [DecidableEq K] [DecidableEq J] [DecidableEq E] [DecidableEq k]
  {d s n a : ℕ} (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)
  (B : Layout n D J) (A c : K) (mk : K → K → E)
  (e : k →+* K) (base : k ≃ Fin (s*s)) (ι : J →+* K) (enc : J ≃ Fin ((s*s)^2))

def countedEntries :=
  let zs := points e base A c
  let get := Sample.Cost.observed D B.plan.map index (activeList B.plan.scalar)
    A c mk ι enc B.plan.data B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair
  Sample.Cost.entries (RatioReport.scale D.alpha zs) zs get

theorem countedEntries_eq :
    (countedEntries D B A c mk e base ι enc).1 =
      RatioReport.entries (RatioReport.scale D.alpha (points e base A c))
        (points e base A c) (samples D B A c mk ι enc) :=
  Sample.Cost.projected_entries D B.plan.map index (activeList B.plan.scalar)
    A c mk ι enc B.plan.data B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair _ _

def countedReport (x y : K) : Option Report × ℕ × ℕ :=
  let zs := points e base A c
  let δ := RatioReport.scale D.alpha zs
  let rows := countedEntries D B A c mk e base ι enc
  let ys := rows.1.map Prod.fst
  let r := RatioReport.checked P ys.toFinset (D.alpha*δ)
    (RatioReport.decoder δ (BinaryTwo.Fast.direct d s zs D.alpha⁻¹)) ys
    (RatioReport.lookup rows.1) x y
  (r.1,rows.2,r.2)

theorem countedReport_eq (sz : BinaryTwo.Size d s) (x y : K) :
    (countedReport P D B A c mk e base ι enc x y).1 =
      report sz P D B A c mk e base ι enc x y ∧
    (countedReport P D B A c mk e base ι enc x y).2.2 =
      (RatioReport.report sz P D A c e base (samples D B A c mk ι enc) x y).2 := by
  simp only [countedReport,countedEntries_eq,report,RatioReport.report,RatioReport.ratios]
  exact ⟨trivial,trivial⟩

theorem countedReport_bound [Fintype J] (sz : BinaryTwo.Size d s) (x y : K)
    (hn : 4 ≤ n) (hq : s*s ≤ 2^14*n^2) (cover : B.plan.Covers) (size : B.SizeBound) :
    (countedReport P D B A c mk e base ι enc x y).2.1 ≤ 2^47*n^6 ∧
    (countedReport P D B A c mk e base ι enc x y).2.2 ≤ 2^22*n^4 := by
  have hlarge : 8 ≤ s*s := by have := P.N_eq; have := P.d_le; omega
  have hx : Fintype.card (Option J) ≤ (s*s)^2+1 := by
    rw [Fintype.card_option,Fintype.card_congr enc,Fintype.card_fin]
  constructor
  · exact Sample.Cost.standard D B.plan.map index (activeList B.plan.scalar)
      A c mk ι enc B.plan.data B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair
      (RatioReport.scale D.alpha (points e base A c)) (points e base A c)
      cover.scalar cover.projective (activeList_covers cover.scalar) hlarge size.scalar
      ((activeList_length _).trans size.scalar) hx (points_length e base A c) hq
  rw [(countedReport_eq P D B A c mk e base ι enc sz x y).2]
  exact RatioReport.report_cost sz P D e base _ A c x y hn hq

end BinarySecant.Result
