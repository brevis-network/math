import BinaryTwo.PreparedLog
import BinaryHermite.PointReport

/-!
# Order and logarithm after explicit curve preparation

The outer option records rejection of a curve or a table. A returned
report certifies both the period and the logarithm or nonmembership.
-/

namespace BinaryTwo.PreparedLog

open BinaryHermite (PointDecoder Square Report)
open BinaryHecke BinaryHecke.BinaryRoots BinaryKummer BinaryLog

variable {n a s d : ℕ} {k K J G : Type*}
  [Field k] [CharP k 2] [Fintype k] [DecidableEq k]
  [Field K] [CharP K 2] [DecidableEq K] [Algebra k K] [Field J]

def report (p : Size d s) (P : Square n a (s*s) d)
    (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
    (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
    (build : (B : Bundle k K s d) → Table n B) (x y : K) : Option Report :=
  withCurve P enc basis fun B =>
    (decoder p).report P B.D (algebraMap k K B.A) (algebraMap k K B.c) (Model.mk B.A B.hc)
      (algebraMap k K) ι enc labels (build B) x y

variable [Fintype K] [Field G] [Fintype G]
  (p : Size d s) (P : Square n a (s*s) d)
  (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
  (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
  (build : (B : Bundle k K s d) → Table n B)
  (hK : Fintype.card K = (s*s)^d) (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

include hK hG hx hy

theorem report_sound (r : Report)
    (hr : report p P enc basis ι labels build (f x) (f y) = some r) :
    Report.Valid x y r := by
  rw [report,withCurve_iff] at hr
  obtain ⟨B,_,hb⟩ := hr
  exact (decoder p).report_sound P B.D B.hA B.hC (algebraMap k K) ι enc labels (build B)
    hK hG f x y hx hy r hb

theorem report_eq_run :
    (report p P enc basis ι labels build (f x) (f y)).map Report.answer =
      run p P enc basis ι labels build (f x) (f y) := by
  unfold report run withCurve
  cases prepareCurve enc basis (large P) with
  | none => rfl
  | some B =>
    exact (decoder p).report_eq_run P B.D B.hA B.hC (algebraMap k K) ι enc labels (build B)
      hK hG f x y hx hy

theorem report_complete [Fintype J] (R : Model.RealizesCyclicTraces k)
    (ht : ∀ B, prepareCurve enc basis (large P) = some B →
      ∃ W : Projection K ((s*s)^d-1) (Square.remaining n (s*s)),
        Finish.Relative B.D W (build B)) :
    ∃ r, report p P enc basis ι labels build (f x) (f y) = some r ∧ Report.Valid x y r := by
  obtain ⟨B,hB⟩ := p.prepare_success (large P) P.N_even R enc basis hK
  obtain ⟨W,hW⟩ := ht B hB
  obtain ⟨r,hr,hvalid⟩ := (decoder p).report_complete P B.D B.hA B.hC
    (algebraMap k K) ι enc labels (build B) hK hG f x y hx hy B.model B.hmk W hW
  exact ⟨r,(withCurve_iff _ _ _ _ _).mpr ⟨B,hB,hr⟩,hvalid⟩

end BinaryTwo.PreparedLog
