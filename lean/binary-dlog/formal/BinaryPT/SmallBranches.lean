import BinaryPT.Smooth
import BinaryPT.Tiny
import BinaryPT.Validation

/-!
# The two branches without an auxiliary curve

The small-factor branch uses the result of trial division. Correctness
of each resulting period and least-exponent report identifies it with
the canonical public output.
-/

namespace BinaryPT

theorem Task.smooth_report : P Task.smoothWord (fun i => i.val.answer) := by
  have hr := Task.smooth_params.smoothReport
    (Task.field.reindex (fun i : Task.Smooth => i.val))
    (Task.base_value.reindex Subtype.val) (Task.target_value.reindex Subtype.val)
    (fun i => i.property.2) (fun i => i.val.cardinal) (fun i => i.val.hx) (fun i => i.val.hy)
  apply Task.program_of_valid Subtype.val hr
  intro i
  exact BinaryHermite.Square.smoothReport_correct _ i.property.2 i.val.cardinal
    i.val.x i.val.y i.val.hx i.val.hy

theorem uniform_of_large (h : P Task.largeWord (fun i => i.val.answer)) : Uniform :=
  assemble Request.check Task.tiny_report Task.remaining h Task.smooth_report

end BinaryPT
