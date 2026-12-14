import BinaryPT.ChooseCurve
import BinaryPT.GeoInput

/-!
# Reading a prepared curve on legal inputs

The field tower has the computed quotient as its top field and a
compatible copy of the quadratic field. Any prepared curve in this
tower gives the same public report. This uses correctness and uniqueness
of the least exponent and period.
-/

namespace BinaryPT.CurveBranch

open BinaryCircle BinaryHecke BinaryHermite
open BinaryPT.Task (Large largeWord large_params)

scoped instance baseQuadratic (i : Large) : Algebra (k i) (J i) :=
  (Tower.baseMap i.property.1 (modulus i)).toAlgebra

scoped instance quadraticAmbient (i : Large) : Algebra (J i) (K i) :=
  (Tower.quadraticMap i.property.1 (modulus i)).toAlgebra

scoped instance compatible (i : Large) : IsScalarTower (k i) (J i) (K i) :=
  Tower.scalarTower i.property.1 (modulus i)

abbrev tables (B : ∀ i, Bundle i) :=
  PGeoInput largeWord base labels (fun i => algebraMap (J i) (K i)) (fun i => (B i).D)

def report (B : ∀ i, Bundle i) (i : Large) : Option Report :=
  BinarySecant.Prepared.report (Task.Large.size i) (Task.Large.square i) (base i)
    (labels i) (B i) (embedding i i.val.x) (embedding i i.val.y)

theorem correct (B : ∀ i, Bundle i) (i : Large) :
    ∃ r, report B i = some r ∧ Report.Valid i.val.x i.val.y r :=
  BinarySecant.Prepared.complete (Task.Large.size i) (Task.Large.square i)
    (base i) (labels i) (B i) (cardK i) (hd' i) i.property.2 i.val.cardinal
    (embedding i) i.val.x i.val.y i.val.hx i.val.hy

theorem accepted (B : ∀ i, Bundle i) (i : Large) : (report B i).isSome = true :=
  Option.isSome_iff_exists.mpr ((correct B i).imp fun _ hr => hr.1)

theorem answer (B : ∀ i, Bundle i) (h : P largeWord (report B)) :
    P largeWord (fun i => i.val.answer) := by
  apply h.congr
  intro i
  obtain ⟨r,hr,hv⟩ := correct B i
  exact hr.trans (i.val.answer_eq r hv).symm

variable {B : ∀ i, Bundle i}

theorem alpha (h : tables B) : P largeWord (fun i => (B i).D.alpha) := by
  apply (arithmetic.pointX h.lang).congr
  intro i
  rw [Elliptic.Data.alpha,(B i).coord]

theorem coeffA (h : tables B) :
    P largeWord (fun i => algebraMap (k i) (K i) (B i).A) :=
  h.baseAmbient (.self _) h.coeffA

theorem coeffC (h : tables B) :
    P largeWord (fun i => algebraMap (k i) (K i) (B i).c) :=
  h.baseAmbient (.self _) h.coeffC

end BinaryPT.CurveBranch
