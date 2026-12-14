import BinaryPT.InputField
import BinaryPT.ListMap
import BinaryPT.FindMinimum

/-!
# Exhaustive search below degree four

Both the least exponent and the period are read from the first successful
tests on a fixed list. A missing positive period in that list means 7.
-/

namespace BinaryPT

open BinaryHermite

namespace PField

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Pack (K i)] {x y : ∀ i, K i}

theorem tiny (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => BinaryHermite.tiny (x i) (y i)) := by
  refine ((P.const X (List.range 7)).find?
    (p:=fun i j => decide (x i^j=y i)) ?_).congr ?_
  · intro J Y σ hs j _ hj
    exact (h.pull hs).eq ((h.pull hs).pow (hx.pull hs) hj) (hy.pull hs)
  · intro i
    exact find_minimum 7 (fun j => x i ^ j = y i)

theorem tinyPeriod (h : PField X K) (hx : P X x) :
    P X (fun i => Report.tinyPeriod (x i)) := by
  refine (((P.const X (List.range 7)).find?
    (p:=fun i j => decide (0<j ∧ x i^j=1)) ?_).getD (P.const X 7)).congr ?_
  · intro J Y σ hs j _ hj
    have hg := h.pull hs
    exact (((P.const Y 0).nlt hj).band
      (hg.eq (hg.pow (hx.pull hs) hj) hg.one)).congr fun j => by simp
  · intro i
    rw [find_minimum]
    unfold Report.tinyPeriod
    dsimp only
    split <;> rfl

theorem tinyReport (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => Report.tinyReport (x i) (y i)) :=
  (h.tinyPeriod hx).pair (h.tiny hx hy)

end PField

theorem Task.tiny_report : P Task.tinyWord (fun i => i.val.answer) := by
  apply Task.program_of_valid Subtype.val
    ((Task.field.tinyReport Task.base_value Task.target_value).reindex Subtype.val)
  exact fun i => Report.tinyReport_correct i.property i.val.cardinal i.val.x i.val.y i.val.hx

end BinaryPT
