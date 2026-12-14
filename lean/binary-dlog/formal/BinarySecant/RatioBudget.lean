import BinarySecant.Result
import BinarySecant.SampleCost
import BinarySecant.ProjectedLayout
import BinaryTwo.PreparedCost

/-!
# Arithmetic accounting after the single-pencil solve

The measured execution stores projected samples once and uses the
same verified ratio computation as the result theorem. Its arithmetic
budget combines the sample-access count, binary powers, Bézout products
and two decoder schedules. All bounds apply to rejected tables too.

The counters distinguish the postprocessing field
operations and oracle calls from the matrix's weighted integer
schedule, coefficient requests and memory payload. They exclude the
cost of providing a field operation or a geometric map, curve search,
enumerating the sample positions, and allocation of lists.
-/

namespace BinarySecant.RatioBudget

open BinaryCircle BinaryHecke BinaryHermite
open BinaryHermite.Family (points points_length)
open BinaryTwo.PreparedCost (work Within work_bound points_strict)

structure Charge where
  samples : ℕ
  targets : BinaryTwo.PreparedCost.Work
  positions : ℕ

/-- Include addition and inversion of the anchor denominator, the
scaling of the input base, and the decoder parameter inversion.
Each of the four interpolation calls can rescale each position once. -/
def Charge.total (w : Charge) : ℕ :=
  w.samples + w.targets.arithmetic + 4 + 4*w.positions

structure Bound (n : ℕ) (w : Charge) : Prop where
  samples : w.samples ≤ 2^47*n^6
  targets : Within n w.targets
  combined : w.total ≤ 2^51*n^6

section General

variable {K J E k : Type*} [Field K] [Field J] [AddCommGroup E] [Field k]
  [DecidableEq K] [DecidableEq J] [DecidableEq E] [DecidableEq k]
  {d s n a : ℕ} (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
  (D : Elliptic.Data (s*s) d E K) (B : Layout n D J)
  (A c : K) (mk : K → K → E) (e : k →+* K) (base : k ≃ Fin (s*s))
  (ι : J →+* K) (enc : J ≃ Fin ((s*s)^2)) (x y : K)

def tableAt (δ : K) (zs : List K) :=
  Sample.Cost.entries δ zs (Sample.Cost.observed D B.plan.map index
    (activeList B.plan.scalar) A c mk ι enc B.plan.data
    B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair)

def table :=
  let zs := points e base A c
  tableAt D B A c mk ι enc (RatioReport.scale D.alpha zs) zs

theorem table_eq :
    (table D B A c mk e base ι enc).1 = RatioReport.entries
      (RatioReport.scale D.alpha (points e base A c)) (points e base A c)
      (Result.samples D B A c mk ι enc) :=
  Sample.Cost.projected_entries D B.plan.map index (activeList B.plan.scalar)
    A c mk ι enc B.plan.data B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair _ _

def run (_sz : BinaryTwo.Size d s) (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)
    (B : Layout n D J) (A c : K) (mk : K → K → E) (e : k →+* K)
    (base : k ≃ Fin (s*s)) (ι : J →+* K) (enc : J ≃ Fin ((s*s)^2)) (x y : K) :
    Option Report × Charge :=
  let zs := points e base A c
  let δ := RatioReport.scale D.alpha zs
  let rows := tableAt D B A c mk ι enc δ zs
  let ys := rows.1.map Prod.fst
  let recover := BinaryTwo.Fast.direct d s zs D.alpha⁻¹
  let r := RatioReport.checked P ys.toFinset (D.alpha*δ) (RatioReport.decoder δ recover)
    ys (RatioReport.lookup rows.1) x y
  (r.1,⟨rows.2,work d s zs.length r.2,zs.length⟩)

/-- No sample, rank or comparison hypothesis enters this equality. -/
theorem run_eq :
    run sz P D B A c mk e base ι enc x y =
      let r := RatioReport.report sz P D A c e base (Result.samples D B A c mk ι enc) x y
      (r.1,⟨(table D B A c mk e base ι enc).2,work d s (points e base A c).length r.2,(points e base A c).length⟩) := by
  have he := table_eq D B A c mk e base ι enc
  unfold table at he
  simp only [run,he]
  rfl

theorem result_eq :
    (run sz P D B A c mk e base ι enc x y).1 =
      Result.report sz P D B A c mk e base ι enc x y := by
  rw [run_eq]
  rfl

variable [Fintype J] (hn : 4 ≤ n) (hq : s*s ≤ 2^14*n^2) (cover : B.plan.Covers)
  (size : B.SizeBound)

include hn hq cover size in
theorem post_bound : Bound n (run sz P D B A c mk e base ι enc x y).2 := by
  have hlarge : 8 ≤ s*s := by have := P.d_le; have := P.N_eq; omega
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hX : Fintype.card (Option J) ≤ (s*s)^2+1 := by rw [Fintype.card_option,hJ]
  have hT : (table D B A c mk e base ι enc).2 ≤ 2^47*n^6 :=
    Sample.Cost.standard D B.plan.map index (activeList B.plan.scalar)
      A c mk ι enc B.plan.data B.plan.scalar B.plan.quadratic B.plan.projective B.plan.pair
      _ (points e base A c) cover.scalar cover.projective (activeList_covers cover.scalar)
      hlarge size.scalar ((activeList_length _).trans size.scalar) hX (points_length e base A c) hq
  have hR := RatioReport.report_cost sz P D e base (Result.samples D B A c mk ι enc)
    A c x y hn hq
  have hw := work_bound sz hn hq (points_strict e base A c) hR
  rw [run_eq]
  refine ⟨hT,hw,?_⟩
  have hh := hw.arithmetic
  have hp : 1 ≤ n^6 := Nat.one_le_pow _ _ (by omega)
  have hz := (points_length e base A c).trans hq
  have hl : n^2 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  dsimp only [Charge.total]
  omega

end General

open BinaryCircle.FinitePlan
open BinaryTwo.Parameters (q square size_input q_bound_input)

/-- Simultaneous bounds for the concrete single-chart system and the
postprocessing on its output. The first component counts incoming
matrix coefficients, with a separate weighted cost for elimination.
No geometric comparison or existence hypothesis is used here. -/
theorem standard {k K J : Type} [Field k] [Field K] [Field J]
    [Algebra k K] [Algebra k J] [DecidableEq k] [DecidableEq K] [DecidableEq J]
    [CharP k 2] [CharP J 2] [Fintype k] [Fintype J] {n : ℕ} {A C : k}
    (hn : 4 ≤ n) (base : k ≃ Fin (q (2*n))) (enc : J ≃ Fin ((q (2*n))^2))
    (ι : J →+* K) (D : Elliptic.Data (q (2*n)) (2*n) (Model.Point K A C) K)
    (hc : C ≠ 0) (x y : K) :
    let P := square (by omega : 2 ≤ n)
    let L := layout base enc ι D hc P
    let e := algebraMap k K
    let r := run (size_input hn) P D L (e A) (e C) (Model.mk A hc) e base ι enc x y
    Projected.layoutEntries L ≤ 2^73*n^10 ∧
      (Projected.layoutWork L).weight n ≤ 2^105*n^15 ∧
      (∀ rs, Projected.layoutBits L rs ≤ 2^58*n^9) ∧
      r.1 = Result.report (size_input hn) P D L (e A) (e C) (Model.mk A hc) e base ι enc x y ∧
      Bound n r.2 := by
  let P := square (by omega : 2 ≤ n)
  obtain ⟨hw,hb⟩ := Projected.standard_budget hn base enc ι D hc
  refine ⟨Projected.standard_entries hn base enc ι D hc,hw,hb,?_,?_⟩
  · exact result_eq _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact post_bound (size_input hn) P D (layout base enc ι D hc P)
      _ _ _ _ base ι enc x y hn (q_bound_input hn)
      (covers base enc ι D hc P) (layout_size base enc ι D hc P)

end BinarySecant.RatioBudget
