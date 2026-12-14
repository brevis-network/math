import BinarySecant.Window
import BinarySecant.Sample

/-!
# Relabeling the single secant chart

Only one chart and the active projection are used here. The relative
values come from divisor sections on the curve. The comparison
identity is required solely on the projection. The labels used for
the proof can be transported to the finite computation, including the
source map, the active indices, and the odd center.
-/

namespace BinaryCircle.Reindex

open BinaryHecke BinarySecant

variable {T Γ X I T' Γ' X' I' R : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [AddCommGroup T'] [AddCommGroup Γ'] [CommRing R]
  {B : Data T Γ X I R} {C : Data T' Γ' X' I' R} (e : Reindex B C)

include e in
theorem single_window (h : Window (C.b true)) : Window (B.b true) :=
  Window.pullback e.scalar (by rwa [e.representative])

variable [Fintype X] [Fintype X']

theorem single_sum (p : X' → R) (a : T) (i k : I) :
    (∑ x, (B.mult true a i k x : R) * p (e.line x)) =
      ∑ y, (C.mult true (e.scalar a) (e.pair (B.b true-a) i)
        (e.pair (B.b true+a) k) y : R) * p y :=
  e.sum (fun _ => p) true a i k

/-- Relabel a solution. The omitted chart and its fibers never enter
the equivalence. -/
theorem single (v : T' → R) (p : X' → R) :
    Single B (v ∘ e.scalar) (p ∘ e.line) ↔ Single C v p := by
  constructor
  · intro h
    constructor
    · intro t
      obtain ⟨a,rfl⟩ := e.scalar.surjective t
      simpa only [Function.comp_apply,map_neg] using h.even a
    · intro t
      obtain ⟨w,rfl⟩ := e.quadratic.surjective t
      simpa only [Function.comp_apply,e.label,e.theta,e.partner] using h.fiber w
    · intro a i k
      obtain ⟨b,rfl⟩ := e.scalar.surjective a
      obtain ⟨i,rfl⟩ := (e.pair (B.b true-b)).surjective i
      obtain ⟨k,rfl⟩ := (e.pair (B.b true+b)).surjective k
      simpa only [Function.comp_apply,e.single_sum,e.total,map_add,map_sub,e.representative]
        using h.circle b i k
  · intro h
    constructor
    · intro t
      simpa only [Function.comp_apply,map_neg] using h.even (e.scalar t)
    · intro t
      rw [Function.comp_apply,e.label,e.theta,e.theta,e.partner,h.fiber]
    · intro a i k
      simp only [Function.comp_apply,e.single_sum,e.total,map_add,map_sub,e.representative]
      exact h.circle _ _ _

theorem push_single {v : T → R} {p : X → R} (h : Single B v p) :
    Single C (v ∘ e.scalar.symm) (p ∘ e.line.symm) := by
  apply (e.single _ _).mp
  simpa only [Function.comp_def,AddEquiv.symm_apply_apply,Equiv.symm_apply_apply] using h

include e in
theorem single_cross (h : ∀ v p w r, Single C v p → Single C w r →
    OddPairing.Cross (v ∘ index) (w ∘ index)) :
    ∀ v p w r, Single B v p → Single B w r →
      OddPairing.Cross (v ∘ index) (w ∘ index) := by
  intro v p w r hv hw i j
  simpa only [Function.comp_apply,Window.activeEquiv_index,AddEquiv.symm_apply_apply] using
    h _ _ _ _ (e.push_single hv) (e.push_single hw)
      (Window.activeEquiv e.scalar i) (Window.activeEquiv e.scalar j)

end BinaryCircle.Reindex

namespace BinarySecant

open BinaryCircle BinaryHecke BinaryKummer BinaryHermite
open Square (remaining)

variable {q n d a : ℕ} {K E T Γ X I T' Γ' X' I' : Type*} [Field K] [AddCommGroup E]
  [AddCommGroup T] [AddCommGroup Γ] [AddCommGroup T'] [AddCommGroup Γ']
  {D : Elliptic.Data q d E K} [Fintype X]

/-- The relations used by the projected solver on one chart. -/
structure Relations (B : Plan n D T Γ X I) : Prop where
  crosses : ∀ v p w r, Single B.data v p → Single B.data w r →
    OddPairing.Cross (v ∘ index) (w ∘ index)
  reference : ∀ W : Projection K (q^d-1) (remaining n q), ∃ v p,
    Single B.data v p ∧ Bridge.Relative B.map v (Bridge.target D W)
  neg : ∀ x, B.map (-x) = -B.map x
  cover : ∀ x : D.twist, x ≠ 0 ∧ D.x x.val ≠ 0 → B.map x ∈ Set.range index
  window : Window (B.data.b true)

namespace Relations

variable {B : Plan n D T Γ X I} {C : Plan n D T' Γ' X' I'}

/-- The supplied divisor formulas give a true single-chart solution
and compatibility of the sample map with inversion. -/
theorem of_sections (s : Square n a q d) {u : (ZMod (remaining n q))ˣ}
    (hs : B.Sections u) (hv : B.data.Valid q u)
    (hw : Window (B.data.b true)) (hc : Sample.Covered D B.map index)
    (hcross : ∀ v p w r, Single B.data v p → Single B.data w r →
      OddPairing.Cross (v ∘ index) (w ∘ index)) : Relations B where
  crosses := hcross
  reference W := by
    obtain ⟨v,p,h,hrel⟩ := hs.reference s hv W
    exact ⟨v,p true,single h,hrel⟩
  neg x := by
    cases hs with
    | cover _ _ _ _ _ _ _ _ ψ he _ _ _ _ _ =>
      rw [he,map_neg]
  cover := hc
  window := hw

theorem reindex [Fintype X'] (h : Relations C) (e : Reindex B.data C.data)
    (hm : C.map = e.scalar ∘ B.map) : Relations B where
  crosses := e.single_cross h.crosses
  reference W := by
    obtain ⟨v,p,hp,hr⟩ := h.reference W
    rw [hm] at hr
    exact ⟨_,_,(e.single _ _).mpr hp,hr⟩
  neg x := by
    apply e.scalar.injective
    rw [map_neg,← Function.comp_apply (f:=e.scalar) (g:=B.map),
      ← Function.comp_apply (f:=e.scalar) (g:=B.map),← hm,h.neg]
  cover x hx := by
    obtain ⟨i,hi⟩ := h.cover x hx
    rw [hm,Function.comp_apply] at hi
    refine ⟨Window.activeEquiv e.scalar.symm i,?_⟩
    rw [Window.activeEquiv_index,hi,AddEquiv.symm_apply_apply]
  window := e.single_window h.window

end Relations
end BinarySecant

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [CharP k 2] [CharP K 2] [CharP J 2] [CharP L 2]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D n) (P : Square n a q d)
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

/-- Return from the geometric labels to the actual computed layout. -/
theorem finite_relations (h : Relations (S.geometricPlan P base enc ι hι hc)) :
    Relations (FinitePlan.layout base enc ι D hc P).plan := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  rw [FinitePlan.layout,S.coefficient_selected P base,FinitePlan.layoutAt_eq]
  let e := S.frame P base enc ι hι hc
  exact h.reindex (e.reindex P) e.map

end BinaryCircle.Nu.Extension
