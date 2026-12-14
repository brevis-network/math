import BinarySecant.Incidence
import BinarySecant.EdgeSwap
import BinarySecant.MatchInterior
import BinarySecant.NormApplication

/-!
# The secant comparison on a single pencil

Every column is either a graph or a corrected boundary incidence.
The ordinary graph coincidence count and the correction on the
tangent rows use opposite orders of the two shifts. Their sum gives
the symmetry of the mixed column product. The square-modulus norm
then gives proportionality of all the projected scalar solutions.
-/

namespace BinarySecant.Quadric

open BinaryCircle BinaryCircle.Plane BinaryHecke BinaryHermite
open BinarySecant.Tangent

variable {T Γ I J R k Z : Type*} [AddCommGroup T] [AddCommGroup Γ] [Field J]
  [DecidableEq Γ] [DecidableEq J] [DecidableEq I] [Field k] [CharP k 2] [DecidableEq k]
  [CommRing R] [CommRing Z]
  {D : Data T Γ (Option J) I R} {q : ℕ} {u : Rˣ}
  {U : Covers Γ J} {P : Pencil D} (Q : Quadric P U q k)
  (S : Section D q U) (H : D.Valid q u) (h : Zˣ)

include Q S H in
theorem columns (r : Active T) (x : Option J) :
    (∃ π, ∀ a, matrix P U q h r a x = plot Z π a) ∨
      ∃ i j, ∀ a, matrix P U q h r a x = edge h i j a := by
  by_cases hx : x ∈ Set.range (D.z true)
  · obtain ⟨t,rfl⟩ := hx
    exact Or.inr ⟨_,_,fun a => S.matrix_boundary P h H r a t⟩
  obtain ⟨π,hπ,_⟩ := EdgeSwap.interior_plot Q.e (Q.F r x) (fun a => matrix P U q h r a x)
    (Q.invertible r x hx) (S.matrix_quadric P h Q r x hx)
  exact Or.inl ⟨π,congrFun hπ⟩

include Q S in
omit [DecidableEq I] [DecidableEq k] [CharP k 2] in
theorem boundary (r : Active T) (t : T) (i j : I) :
    (Q.F r (D.z true t)).eval (Q.e i) (Q.e j) = 0 ↔
      i = P.v (t+r.val) ∨ j = P.v (t-r.val) :=
  (Q.incidence r _ (i,j)).trans (S.boundary_eval P r (i,j) t)

variable [Fintype I] [Fintype (Trace D)]

omit [Fintype I] [Field J] [DecidableEq Γ] [DecidableEq J] in
private theorem free (P : Pencil D) (r : Active T) (t : T) :
    ∀ a ∈ Norm.special P, a.1 ≠ P.v (t+r.val) ∧ a.2 ≠ P.v (t-r.val) :=
  fun a ha => ⟨fun he => regular P r a t (Or.inl he) ha,
    fun he => regular P r a t (Or.inr he) ha⟩

include Q S H in
theorem one_edge (r s : Active T) (t : T) (y : Option J)
    (hy : y ∉ Set.range (D.z true)) :
    Gram.entry (weight h (Norm.special P)) (matrix P U q h r) (matrix P U q h s) (D.z true t) y =
      2*(h⁻¹).val - if polar (Q.F r (D.z true t)) (Q.F s y) = 0 then 1 else 0 := by
  simp only [Gram.entry,S.matrix_boundary P h H r]
  exact EdgeSwap.edge_interior Q.e h (Norm.special P)
    (Q.F s y) (Q.F r (D.z true t)) (fun a => matrix P U q h s a y) _ _
    (Q.invertible s y hy) (S.matrix_quadric P h Q s y hy) (Q.boundary S r t) (free P r t)

variable [Fintype J] [Fintype k]

include Q S H in
theorem mixed (W : Window (D.b true)) (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (hh : h.val = (q:Z)+1) (r s : Active T) (hrs : r ≠ s) (hop : r ≠ -s)
    (x y : Option J) :
    Gram.entry (weight h (Norm.special P)) (matrix P U q h r) (matrix P U q h s) x y =
    Gram.entry (weight h (Norm.special P)) (matrix P U q h s) (matrix P U q h r) x y := by
  have hc : (Fintype.card I : Z) = h.val := by
    rw [Fintype.card_congr Q.e,Fintype.card_option,hk,Nat.cast_add,Nat.cast_one,hh]
  have hsr : s ≠ -r := fun hsr => hop (by rw [hsr,neg_neg])
  by_cases hx : x ∈ Set.range (D.z true)
  · obtain ⟨t,rfl⟩ := hx
    by_cases hy : y ∈ Set.range (D.z true)
    · obtain ⟨w,rfl⟩ := hy
      simp only [Gram.entry,S.matrix_boundary P h H]
      exact EdgeSwap.edge_edge_swap h hc _ W P.v P.v_add r s hrs hop t w (free P r t) (free P s t)
    rw [Q.one_edge S H h r s t y hy,Q.one_edge S H h s r t y hy]
    simp only [Q.polarization r s hrs hop]
  by_cases hy : y ∈ Set.range (D.z true)
  · obtain ⟨w,rfl⟩ := hy
    simp only [Gram.entry,S.matrix_boundary P h H]
    rw [EdgeSwap.interior_edge Q.e h (Norm.special P) (Q.F r x) (Q.F s (D.z true w))
      (fun a => matrix P U q h r a x) _ _ (Q.invertible r x hx)
      (S.matrix_quadric P h Q r x hx) (Q.boundary S s w) (free P s w),
      EdgeSwap.interior_edge Q.e h (Norm.special P) (Q.F s x) (Q.F r (D.z true w))
      (fun a => matrix P U q h s a x) _ _ (Q.invertible s x hx)
      (S.matrix_quadric P h Q s x hx) (Q.boundary S r w) (free P r w)]
    simp only [Q.polarization r s hrs hop]
  exact Match.interior_scaled Q.e h (S:=Norm.special P) P.special_injective rfl
    (x:=x) (y:=y) (Q.injective r) (Q.injective s)
    (Q.invertible r x hx) (Q.invertible s y hy) (Q.invertible s x hx) (Q.invertible r y hy)
    (Q.polarization r s hrs hop x y) (Q.determinant r s hrs hop x y)
    (f:=fun a => matrix P U q h r a x) (g:=fun a => matrix P U q h s a y)
    (f':=fun a => matrix P U q h s a x) (g':=fun a => matrix P U q h r a y)
    (S.matrix_quadric P h Q r x hx) (S.matrix_quadric P h Q s y hy)
    (S.matrix_quadric P h Q s x hx) (S.matrix_quadric P h Q r y hy)
    (S.matrix_tangent P h hJ r x hx) (S.matrix_tangent P h hJ s y hy)
    (S.matrix_tangent P h hJ s x hx) (S.matrix_tangent P h hJ r y hy)
    (Q.coincidence r s hrs hop x y hx hy) (Q.coincidence s r hrs.symm hsr x y hx hy)
    (by rw [hk,hh])

section Projection

open BinaryHermite.Square

variable {n a d : ℕ} [Fintype T] [Fintype Γ] [CharP J 2]
  {E : Data T Γ (Option J) I (ZMod (remaining n q))}
  {u₀ : (ZMod (remaining n q))ˣ} {P₀ : Pencil E}

/-- The full comparison, restricted to the active scalar projection.
In particular it uses only the circle equations of one chart. -/
theorem controls (Q₀ : Quadric P₀ U q k) (sz : Square n a q d)
    (hL : 1 < remaining n q) (S₀ : Section E q U) (H₀ : E.Valid q u₀)
    (W : Window (E.b true)) (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card E.tr.ker ≤ 2*q)
    (onto : Function.Surjective E.tr) :
    ∀ v p w z, Single E v p → Single E w z →
      OddPairing.Cross (v ∘ index) (w ∘ index) := by
  classical
  obtain ⟨h,hh⟩ := sz.unit_q_add
  have card : Fintype.card I = q+1 := by rw [Fintype.card_congr Q₀.e,Fintype.card_option,hk]
  exact Norm.controls sz hL P₀ H₀ hT hG onto card h hh (matrix P₀ U q h)
    (S₀.matrix_rows P₀ h hh H₀) (Q₀.columns S₀ H₀ h) (Q₀.mixed S₀ H₀ h W hk hJ hh)

end Projection
end BinarySecant.Quadric
