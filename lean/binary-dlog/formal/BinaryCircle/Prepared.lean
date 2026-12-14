import BinaryCircle.Evidence
import BinaryTwo.PreparedReport

/-!
# Preparing the curve and solving with its circle matrix

The construction of the circle data for each curve is a parameter.
The declared geometry assumptions concern the selected curve only.
The solver does not receive a logarithm, a bundle or a divisor witness.
-/

namespace BinaryCircle

open BinaryHecke BinaryHermite BinaryKummer
open BinaryTwo.PreparedLog (Bundle Table)
open BinaryHecke.BinaryRoots (Coordinates)
open Square (remaining)

variable {n a q d s : ℕ} {K E : Type*} [Field K] [AddCommGroup E]

/-- A finite presentation on the quadratic group. The two copies of
the projective line are indexed by Option J. -/
structure Layout (n : ℕ) (D : Elliptic.Data q d E K) (J : Type*) where
  T : Type
  Γ : Type
  [tGroup : AddCommGroup T]
  [gGroup : AddCommGroup Γ]
  [tFinite : Fintype T]
  [gFinite : Fintype Γ]
  [tDecide : DecidableEq T]
  [gDecide : DecidableEq Γ]
  plan : Plan n D T Γ (Option J) (Fin (q+1))

attribute [instance] Layout.tGroup Layout.gGroup Layout.tFinite Layout.gFinite
  Layout.tDecide Layout.gDecide

namespace Layout

variable {J : Type*} [Fintype J] [DecidableEq J]
  {D : Elliptic.Data q d E K} (L : Layout n D J)

/-- The table is independent of the DLP instance. -/
def table [DecidableEq E] : E → ZMod (remaining n q) := L.plan.table

omit [DecidableEq J] in
def Justified (P : Square n a q d) : Prop :=
  L.plan.Covers ∧ (1 < remaining n q → Nonempty (L.plan.GeometryInput P))

end Layout

namespace Prepared

variable {k K J G : Type*}
  [Field k] [CharP k 2] [Fintype k] [DecidableEq k]
  [Field K] [CharP K 2] [DecidableEq K] [Algebra k K]
  [Field J] [DecidableEq J] [Fintype J]

/-- Construct the model using the enumerated base field, then use the
system for that model and check the public table. -/
def run (p : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
    (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
    (circles : (B : Bundle k K s d) → Layout n B.D J) (x y : K) : Option Report :=
  BinaryTwo.PreparedLog.report p P enc basis ι labels (fun B => (circles B).table) x y

variable [Fintype K] [Field G] [Fintype G]
  (p : BinaryTwo.Size d s) (P : Square n a (s*s) d)
  (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
  (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
  (circles : (B : Bundle k K s d) → Layout n B.D J)
  (hK : Fintype.card K=(s*s)^d) (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

include hK hG hx hy

omit [Fintype J] in
theorem sound (r : Report)
    (hr : run p P enc basis ι labels circles (f x) (f y) = some r) :
    Report.Valid x y r :=
  BinaryTwo.PreparedLog.report_sound p P enc basis ι labels
    (fun B => (circles B).table) hK hG f x y hx hy r hr

theorem complete (traces : Model.RealizesCyclicTraces k)
    (h : ∀ B, BinaryTwo.prepareCurve enc basis (BinaryTwo.PreparedLog.large P) = some B →
      (circles B).Justified P) :
    ∃ r, run p P enc basis ι labels circles (f x) (f y) = some r ∧ Report.Valid x y r := by
  apply BinaryTwo.PreparedLog.report_complete p P enc basis ι labels
    (fun B => (circles B).table) hK hG f x y hx hy traces
  intro B hB
  obtain ⟨W⟩ := P.projection_exists hK
  obtain ⟨cover,ev⟩ := h B hB
  exact ⟨W,(circles B).plan.relative (BinaryTwo.decoder p) P (algebraMap k K) ι enc labels
    hK B.hA B.hC B.model B.hmk cover (Plan.relations ev) W⟩

end Prepared
end BinaryCircle
