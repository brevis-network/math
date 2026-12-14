import BinaryCircle.ChoicePlan
import BinaryCircle.PlanePairs

/-!
# Degree-two divisor lists in a finite circle plan

Transport the point count through the two label equivalences. This
also certifies that the default branch of each finite list lookup
is unreachable on a valid choice of input data.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model

variable {T Γ : Type*} [AddCommGroup T] [AddCommGroup Γ] {q d n : ℕ}

namespace Geometry

variable [DecidableEq T] [DecidableEq Γ] (g : Geometry T Γ) (xs : List T) (ys : List Γ)
  (len : ∀ t, (g.pairList xs ys t).length = q+1)

theorem pair_getD (t : T) (i : Fin (q+1)) :
    (g.pairList xs ys t).getD i.val (0,0) = g.pair xs ys len t i := by
  have hi : i.val < (g.pairList xs ys t).length := by rw [len]; exact i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
    pair,List.get_eq_getElem]
  rfl

include len in
theorem pair_getD_sum (t : T) (i : Fin (q+1)) :
    ((g.pairList xs ys t).getD i.val (0,0)).1 +
    ((g.pairList xs ys t).getD i.val (0,0)).2 = g.ι t := by
  rw [g.pair_getD xs ys len,g.pair_sum]

end Geometry

namespace PointChoices.Alignment

variable {k J L : Type} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq L] {A C : k}
  {D₀ : Elliptic.Data q d (Point J A C) J}
  {B : PointChoices T Γ} {S : Nu.Extension L D₀ n} (e : B.Alignment S)

include e in
theorem marked_distinct : B.marked ≠ -B.marked := by
  intro he
  apply Nu.mark_distinct S.R.Z
  rw [← e.mark,← map_neg,← he]

/-- The finite trace kernel has the same size as the geometric trace
kernel, by commutation of the chosen equivalences with the trace. -/
def traceKernelEquiv : B.geometry.tr.ker ≃ (Nu.tr S.R.Z.π').ker where
  toFun z := ⟨e.β z.val,by
    rw [AddMonoidHom.mem_ker,← e.trace,AddMonoidHom.mem_ker.mp z.property,map_zero]⟩
  invFun z := ⟨e.β.symm z.val,by
    rw [AddMonoidHom.mem_ker]
    apply e.α.injective
    rw [e.trace,e.β.apply_symm_apply,AddMonoidHom.mem_ker.mp z.property,map_zero]⟩
  left_inv z := Subtype.ext (e.β.symm_apply_apply _)
  right_inv z := Subtype.ext (e.β.apply_symm_apply _)

variable [CharP k 2] [IsAlgClosed L]

include e in
theorem pair_count :
    Nat.card T + Nat.card B.geometry.tr.ker = 2 * Fintype.card k + 2 := by
  rw [Nat.card_congr e.α.toEquiv,Nat.card_congr e.traceKernelEquiv]
  change Nat.card (Nu.T S.R.Z.π') + Nat.card (Nu.tr S.R.Z.π').ker = _
  rw [S.R.target_frob]
  exact Nu.point_count A S.R.ne

variable [CharP L 2] [DecidableEq T] [DecidableEq Γ]

include e in
theorem pairList_length (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic) (t : T) :
    (B.geometry.pairList B.scalar B.quadratic t).length = Fintype.card k + 1 :=
  B.geometry.pairList_length B.scalar B.quadratic hT hΓ e.trace_onto e.pair_count t

include e in
theorem pairList_length_q (hk : Fintype.card k = q)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic) (t : T) :
    (B.geometry.pairList B.scalar B.quadratic t).length = q + 1 :=
  (e.pairList_length hT hΓ t).trans (congrArg (·+1) hk)

include e in
theorem pair_sum (hk : Fintype.card k = q)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic) (t : T) (i : Fin (q+1)) :
    ((B.geometry.pairList B.scalar B.quadratic t).getD i.val (0,0)).1 +
    ((B.geometry.pairList B.scalar B.quadratic t).getD i.val (0,0)).2 = B.geometry.ι t :=
  B.geometry.pair_getD_sum B.scalar B.quadratic (e.pairList_length_q hk hT hΓ) t i

end PointChoices.Alignment

end BinaryCircle
