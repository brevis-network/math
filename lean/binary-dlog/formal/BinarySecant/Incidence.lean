import BinarySecant.TangentPoints
import BinarySecant.Quadric

/-!
# The weighted incidence matrix of a translated grid

The boundary uses the two rational labels and their common point
correction. Interior columns use ordinary incidence with the computed
plane. All additional multiplicity at a tangent is carried by the row
weight.
-/

noncomputable section

namespace BinarySecant.Tangent

open BinaryCircle Plane

variable {T Γ J I R Z : Type*} [AddCommGroup T] [AddCommGroup Γ] [Field J] [CommRing R]
  [CommRing Z] [DecidableEq Γ] [DecidableEq J] [DecidableEq I]
  {D : Data T Γ (Option J) I R}

/-- The comparison matrix on the common grid of degree-two divisors. -/
def matrix (P : Pencil D) (U : Covers Γ J) (q : ℕ) (h : Zˣ) (r : Active T) :
    Matrix (I × I) (Option J) Z := by
  classical
  exact Matrix.of fun a x =>
    if hx : x ∈ Set.range (D.z true) then
      edge h (P.v (hx.choose + r.val)) (P.v (hx.choose - r.val)) a
    else if (form P U r a).eval x (frob q x) = 0 then 1 else 0

namespace Section

variable {q : ℕ} {u : Rˣ} {U : Covers Γ J}

theorem matrix_boundary (_S : Section D q U) (P : Pencil D) (h : Zˣ)
    (H : D.Valid q u) (r : Active T) (a : I × I) (t : T) :
    matrix P U q h r a (D.z true t) = edge h (P.v (t+r.val)) (P.v (t-r.val)) a := by
  have ht : D.z true t ∈ Set.range (D.z true) := ⟨t,rfl⟩
  rw [matrix,Matrix.of_apply,dif_pos ht,H.z_inj true ht.choose_spec]

theorem matrix_interior (_S : Section D q U) (P : Pencil D) (h : Zˣ)
    (r : Active T) (a : I × I) (x : Option J) (hx : x ∉ Set.range (D.z true)) :
    matrix P U q h r a x = if (form P U r a).eval x (frob q x) = 0 then 1 else 0 := by
  rw [matrix,Matrix.of_apply,dif_neg hx]

variable (S : Section D q U) (P : Pencil D) (h : Zˣ)
include S

theorem matrix_rows [Fintype (Trace D)] [CharP J 2] (hh : h.val = (q:Z)+1)
    (H : D.Valid q u) (r : Active T) :
    Rows.GeometryRows P r (Norm.special P) h (matrix P U q h r) :=
  S.geometryRows P r h hh (matrix P U q h r)
    (S.matrix_boundary P h H r) (S.matrix_interior P h r)

theorem matrix_tangent [Fintype J] (hJ : Fintype.card J = q^2) (r : Active T)
    (x : Option J) (hx : x ∉ Set.range (D.z true)) (t : Trace D) :
    matrix P U q h r (P.k t,P.k (P.shift t)) x = if x = contact D r t then 1 else 0 :=
  S.tangent_entry P r hJ (matrix P U q h r) (S.matrix_interior P h r) x hx t

theorem matrix_quadric {k : Type*} [Field k] [DecidableEq k] (Q : Quadric P U q k)
    (r : Active T) (x : Option J) (hx : x ∉ Set.range (D.z true)) (a : I × I) :
    matrix P U q h r a x =
      if (Q.F r x).eval (Q.e a.1) (Q.e a.2) = 0 then 1 else 0 := by
  rw [S.matrix_interior P h r a x hx]
  simp only [Q.incidence]

end Section

end BinarySecant.Tangent

end
