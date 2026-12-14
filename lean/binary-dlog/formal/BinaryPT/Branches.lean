import BinaryPT.Parameters
import BinaryPT.Specification

/-!
# Dispatch and rejection on all binary coefficient lists

The degree is consulted numerically only on the restricted family of
valid tasks. Elsewhere it is only compared against actual list lengths.
For an implementation that selects different roots or models we use
the uniqueness of a correct report, not equality of the intermediate
data.
-/

namespace BinaryPT

open BinaryCircle BinaryHermite

namespace Task

def standardWord (i : Standard) : Tree := i.val.word

theorem standard_params : Params standardWord (fun i => i.val.n) :=
  params _ (fun _ h => h)

theorem program_of_valid {I : Type} {X : I → Tree} (t : I → Task)
    {r : I → Report} (hr : P X r)
    (hv : ∀ i, Report.Valid (t i).x (t i).y (r i)) :
    P X (fun i => (t i).answer) := by
  have hs : P X (fun i => some (r i)) :=
    hr.raw.treePair (P.const X (Tree.num 0))
  exact hs.congr fun i => ((t i).answer_eq _ (hv i)).symm

theorem active_or_smooth
    (modulus : P standardWord (fun i => i.val.L))
    (large : P largeWord (fun i => i.val.answer))
    (smooth : P smoothWord (fun i => i.val.answer)) :
    P standardWord (fun i => i.val.answer) := by
  apply ((P.const standardWord 1).nlt modulus).branch
  · exact large.reindex (fun i : {j : Standard // decide (1 < j.val.L) = true} => ⟨i.val.val,i.val.property,of_decide_eq_true i.property⟩)
  · refine smooth.reindex (fun i : {j : Standard // decide (1 < j.val.L) = false} => ⟨i.val.val,i.val.property,?_⟩)
    have hl := of_decide_eq_false i.property
    have ht : 0 < i.val.val.L :=
      (BinaryTwo.Parameters.square (by have := i.val.property; omega : 2 ≤ i.val.val.n)).remaining_pos
    omega

theorem program (tiny : P tinyWord (fun i => i.val.answer))
    (standard : P standardWord (fun i => i.val.answer)) :
    P word answer := by
  apply (degree.nlt (P.const word 4)).branch
  · exact tiny.reindex (fun i : {j : Task // decide (j.n < 4) = true} => ⟨i.val,of_decide_eq_true i.property⟩)
  · exact standard.reindex (fun i : {j : Task // decide (j.n < 4) = false} => ⟨i.val,not_lt.mp (of_decide_eq_false i.property)⟩)

end Task

namespace Request

open BinaryTwo.Dense (top top_spec)

/-- A finite validation predicate using the actual input lengths. -/
def test (i : Request) : Bool :=
  decide (i.cs.length=i.n+1) && decide (top i.cs=(i.n,1)) && Rabin.check 1 i.cs &&
  decide (i.xs.length=i.n) && decide (1 ∈ i.xs) &&
  decide (i.ys.length=i.n) && decide (1 ∈ i.ys)

theorem test_iff (i : Request) : test i=true ↔ i.Valid := by
  have hc : Nat.card (ZMod 2) = 2^1 := by rw [Nat.card_zmod,pow_one]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,top_spec,Prod.mk.injEq,Rabin.check_iff hc]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hl,hd,hm⟩,hi⟩,hx⟩,hx'⟩,hy⟩,hy'⟩
    exact ⟨hl,hm,hd,hi,hx,hx',hy,hy'⟩
  · rintro ⟨hl,hm,hd,hi,hx,hx',hy,hy'⟩
    exact ⟨⟨⟨⟨⟨⟨hl,hd,hm⟩,hi⟩,hx⟩,hx'⟩,hy⟩,hy'⟩

/-- The valid branch receives the same tree as its typed representative. -/
theorem uniform (ht : P word test) (hv : P Task.word Task.answer) : Uniform := by
  unfold Uniform
  apply ht.branch
  · let A := {i : Request // test i=true}
    have H (i : A) := i.val.raw_exists ((test_iff i.val).mp i.property)
    let σ (i : A) := (H i).choose
    have hs (i : A) : (σ i).raw = i.val := (H i).choose_spec
    have he : Sub Task.word (fun i : A => i.val.word) σ :=
      (P.input _).congr fun i => congrArg word (hs i).symm
    exact (hv.pull he).congr fun i =>
      (answer_of_task (σ i)).symm.trans (congrArg answer (hs i))
  · apply (P.const _ (none : Option Report)).congr
    intro i
    exact (i.val.reject fun h => Bool.false_ne_true (i.property.symm.trans ((test_iff _).mpr h))).symm

end Request

theorem assemble (check : P Request.word Request.test)
    (tiny : P Task.tinyWord (fun i => i.val.answer))
    (modulus : P Task.standardWord (fun i => i.val.L))
    (large : P Task.largeWord (fun i => i.val.answer))
    (smooth : P Task.smoothWord (fun i => i.val.answer)) :
    Uniform :=
  Request.uniform check (Task.program tiny (Task.active_or_smooth modulus large smooth))

end BinaryPT
