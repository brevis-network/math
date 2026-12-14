import BinaryPT.CurveInput
import BinaryPT.Finish
import BinaryPT.Embed

/-!
# Embedding both inputs and combining the reports

The projected table is an ordinary query on ambient field elements.
Only the small set of positions in the interpolation identity is
queried. The verified acceptance result allows computing the value
of the successful branch directly.
-/

namespace BinaryPT.CurveBranch

open BinaryCircle BinaryHecke BinarySecant
open BinaryPT.Task (Large largeWord large_params)

theorem inputs : PF largeWord (fun i => ⇑(embedding i)) :=
  arithmetic.presentInject (fun i => i.val.M) basis dvd_binary
    (fun i => Fields.modulus_binary_card i.property.1 (modulus i))
    (Task.modulus.reindex Subtype.val) coordinates

theorem curve_data : ∃ B : ∀ i, Bundle i, tables B := by
  obtain ⟨B,hA,hc,hQ,hP⟩ := bundle
  exact ⟨B,large_params.baseField,large_params.quadraticField,arithmetic,
    large_params.baseAmbient modulus,large_params.baseQuadratic modulus coefficients,
    large_params.quadraticAmbient modulus coefficients,
    large_params.baseElements,large_params.quadraticElements,
    large_params.cardinal,large_params.d,large_params.qsmall,large_params.dsmall,
    hA,hc,hQ,hP,fun i => (B i).coord,fun i => (B i).frob⟩

abbrev observation (B : ∀ i, Bundle i) (i : Large) :=
  Result.samples (B i).D
    (FinitePlan.layout (base i) (labels i) (algebraMap (J i) (K i)) (B i).D
      (B i).hc (Task.Large.square i))
    (algebraMap (k i) (K i) (B i).A) (algebraMap (k i) (K i) (B i).c)
    (Model.mk (B i).A (B i).hc) (algebraMap (J i) (K i)) (labels i)

theorem report_of_queries {B : ∀ i, Bundle i} (h : tables B)
    (obs : PF largeWord (observation B)) :
    P largeWord (report B) := by
  have hx : P largeWord (fun i => embedding i i.val.x) :=
    inputs (.self _) (Task.base_value.reindex Subtype.val)
  have hy : P largeWord (fun i => embedding i i.val.y) :=
    inputs (.self _) (Task.target_value.reindex Subtype.val)
  exact Finish.report large_params Task.Large.square Task.Large.size
    (fun i => (B i).D) (fun i => algebraMap (k i) (K i)) base
    arithmetic (alpha h) (coeffA h) (coeffC h) h.baseAmbient h.baseList @obs hx hy
    (fun i => i.val.input_power (embedding i) i.val.x i.val.hx)
    (fun i => i.val.input_power (embedding i) i.val.y i.val.hy)
    (accepted B)

end BinaryPT.CurveBranch
