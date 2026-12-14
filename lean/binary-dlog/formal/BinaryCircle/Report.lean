import BinaryCircle.Table
import BinaryHermite.PointReport

/-!
# Reporting the order and a checkable obstruction

A successful return includes the order of the input base. For a negative
answer the period kills the base but not the target. In addition to
the separate low-degree branch, the purely smooth case needs neither
a point table nor a curve.
-/

namespace BinaryCircle

open BinaryLog BinaryKummer BinaryHecke BinaryHermite
open Square (remaining)

variable {n a q d s : ℕ} {K E T Γ X I J Base G : Type*} [Field K]
  [AddCommGroup E] [AddCommGroup T] [AddCommGroup Γ] [Fintype X]
  [Fintype T] [DecidableEq T] [DecidableEq X] [DecidableEq E]
  [Field J] [Field Base] [DecidableEq Base] [DecidableEq K]

namespace Plan

variable {D : Elliptic.Data q d E K} (B : Plan n D T Γ X I)
  {A c : K} {mk : K → K → E}

/-- Two small-component inputs and a retained-order power recovery for
each of the base and the target. -/
def report (decode : PointDecoder d q K) (P : Square n a q d) (A c : K)
    (mk : K → K → E) (e : Base →+* K) (ι : J →+* K)
    (idx : Base ≃ Fin q) (labels : J ≃ Fin (q^2)) (x y : K) : Option Report :=
  let log := B.table
  decode.report P D A c mk e ι idx labels log x y

variable [Fintype K] [CharP K 2] (decode : PointDecoder d q K)
  (P : Square n a q d) (e : Base →+* K) (ι : J →+* K)
  (idx : Base ≃ Fin q) (labels : J ≃ Fin (q^2))
  (hK : Fintype.card K=q^d) (hA : A^q=A) (hc : c^q=c)
  [Field G] [Fintype G] (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hK hA hc hG hx hy

omit [Fintype X] [Fintype T] in
/-- No circle geometry or table hypothesis enters this result. -/
theorem report_iff (r : Report) :
    B.report decode P A c mk e ι idx labels (f x) (f y) = some r ↔
      PointDecoder.accepts P D A c mk e ι idx labels B.table = true ∧ Report.Valid x y r :=
  decode.report_iff P D hA hc e ι idx labels B.table hK hG f x y hx hy r

/-- With the geometric relations the external rejection branch never
occurs. The internal negative answer has a period certificate. -/
theorem report_complete [Fintype J] (model : Anti.Ordinary D A c)
    (hmk : Finish.Represents D A c mk) (cover : B.Covers) (rel : B.Relations) :
    ∃ r, B.report decode P A c mk e ι idx labels (f x) (f y) = some r ∧ Report.Valid x y r := by
  obtain ⟨W⟩ := P.projection_exists hK
  exact decode.report_complete P D hA hc e ι idx labels B.table hK hG f x y hx hy model hmk W
    (B.relative decode P e ι idx labels hK hA hc model hmk cover rel W)

end Plan

section Cases
variable [Field G] [DecidableEq G]

/-- A lazy dispatch. Neither auxiliary model nor matrix is needed in
the first two branches. The caller supplies a function on the last case. -/
def dispatch (n : ℕ) (x y : G)
    (large : (hn : 4 ≤ n) → 1 < remaining n (BinaryTwo.Parameters.q (2*n)) → Option Report) :
    Option Report :=
  if hn : 4 ≤ n then
    let p := BinaryTwo.Parameters.square (show 2 ≤ n by omega)
    if hl : 1 < remaining n (BinaryTwo.Parameters.q (2*n)) then large hn hl
    else some (p.smoothReport x y)
  else some (Report.tinyReport x y)

variable [Fintype G]

theorem dispatch_sound (hG : Fintype.card G=2^n) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (large : (hn : 4 ≤ n) → 1 < remaining n (BinaryTwo.Parameters.q (2*n)) → Option Report)
    (sound : ∀ hn hl r, large hn hl = some r → Report.Valid x y r)
    (r : Report) (hr : dispatch n x y large = some r) : Report.Valid x y r := by
  unfold dispatch at hr
  split at hr
  next hn =>
    dsimp only at hr
    split at hr
    next hl => exact sound hn hl r hr
    next hl =>
      rw [← Option.some.inj hr]
      have P := BinaryTwo.Parameters.square (by omega : 2 ≤ n)
      have := P.remaining_pos
      exact P.smoothReport_correct (by omega) hG x y hx hy
  next hn =>
    rw [← Option.some.inj hr]
    exact Report.tinyReport_correct (by omega) hG x y hx

theorem dispatch_complete (hG : Fintype.card G=2^n) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (large : (hn : 4 ≤ n) → 1 < remaining n (BinaryTwo.Parameters.q (2*n)) → Option Report)
    (complete : ∀ hn hl, ∃ r, large hn hl = some r ∧ Report.Valid x y r) :
    ∃ r, dispatch n x y large = some r ∧ Report.Valid x y r := by
  unfold dispatch
  split
  next hn =>
    dsimp only
    split
    next hl => exact complete hn hl
    next hl =>
      have P := BinaryTwo.Parameters.square (by omega : 2 ≤ n)
      have := P.remaining_pos
      exact ⟨_,rfl,P.smoothReport_correct (by omega) hG x y hx hy⟩
  next hn => exact ⟨_,rfl,Report.tinyReport_correct (by omega) hG x y hx⟩

end Cases
end BinaryCircle
