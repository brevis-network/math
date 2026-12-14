import BinarySecant.EdgePolar

/-!
# Weighted mixed entries in arbitrary pencil coordinates

The special rows do not meet a boundary line. In a boundary-interior
entry the only nonconstant term is the vanishing indicator of the
mixed determinant polarization. For two boundaries the permutation
of the parameters gives an equality directly in the point group.
-/

namespace BinarySecant.EdgeSwap

open BinaryCircle.Plane

variable {I R : Type*} [DecidableEq I] [CommRing R]

/-- The special-row weight is invisible on a boundary column. -/
theorem weight_edge (h : Rˣ) (S : Finset (I × I)) (a b : I)
    (hs : ∀ p ∈ S, p.1 ≠ a ∧ p.2 ≠ b) (p : I × I) :
    weight h S p * edge h a b p = edge h a b p := by
  by_cases hp : p ∈ S
  · obtain ⟨ha,hb⟩ := hs p hp
    simp [edge,bit,ha.symm,hb.symm]
  · simp [weight,hp]

variable [Fintype I]

theorem edge_edge_swap (h : Rˣ) (hh : (Fintype.card I : R) = h.val)
    (S : Finset (I × I)) {T : Type*} [AddCommGroup T] {Z : T} (H : Window Z)
    (v : T → I) (fiber : ∀ x y, v x = v y ↔ x = y ∨ x+y=Z)
    (r s : Active T) (hne : r ≠ s) (hop : r ≠ -s) (t u : T)
    (hr : ∀ p ∈ S, p.1 ≠ v (t+r.val) ∧ p.2 ≠ v (t-r.val))
    (hs : ∀ p ∈ S, p.1 ≠ v (t+s.val) ∧ p.2 ≠ v (t-s.val)) :
    ∑ p, weight h S p * edge h (v (t+r.val)) (v (t-r.val)) p *
      edge h (v (u+s.val)) (v (u-s.val)) p =
    ∑ p, weight h S p * edge h (v (t+s.val)) (v (t-s.val)) p *
      edge h (v (u+r.val)) (v (u-r.val)) p := by
  simp only [weight_edge h S _ _ hr,weight_edge h S _ _ hs]
  exact Edges.edge_edge_swap h hh H v fiber r s hne hop t u

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem boundary_polar (e : I ≃ Option K) (F G : Raw K) (a b : I)
    (hG : ∀ i j, G.eval (e i) (e j) = 0 ↔ i = a ∨ j = b) :
    polar F G = 0 ↔ F.eval (e a) (e b) = 0 := by
  rw [EdgePolar.polar_comm]
  apply EdgePolar.polar_zero
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [hG,e.injective.eq_iff,e.injective.eq_iff]

omit [Fintype I] in
theorem interior_plot (e : I ≃ Option K) (F : Raw K) (f : I × I → R)
    (hF : singular F ≠ 0)
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0) :
    ∃ σ : Equiv.Perm I, f = plot R σ ∧
      ∀ i j, F.eval (e i) (e j) = 0 ↔ σ i = j := by
  let σ : Equiv.Perm I := e.trans ((Match.perm F hF).trans e.symm)
  have hg (i j : I) : F.eval (e i) (e j) = 0 ↔ σ i = j := by
    rw [Match.graph hF,(show σ i = j ↔ e (σ i) = e j from e.injective.eq_iff.symm)]
    change e j = Match.value F (e i) ↔ e (e.symm (Match.value F (e i))) = e j
    rw [Equiv.apply_symm_apply,eq_comm]
  refine ⟨σ,?_,hg⟩
  funext a
  simp only [hf,plot,bit,hg]

theorem interior_edge (e : I ≃ Option K) (h : Rˣ) (S : Finset (I × I))
    (F G : Raw K) (f : I × I → R) (a b : I)
    (hF : singular F ≠ 0)
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hG : ∀ i j, G.eval (e i) (e j) = 0 ↔ i = a ∨ j = b)
    (hs : ∀ p ∈ S, p.1 ≠ a ∧ p.2 ≠ b) :
    ∑ p, weight h S p * f p * edge h a b p =
      2 * (h⁻¹).val - if polar F G = 0 then 1 else 0 := by
  obtain ⟨σ,rfl,hσ⟩ := interior_plot e F f hF hf
  calc
    _ = ∑ p, plot R σ p * edge h a b p := by
      refine Fintype.sum_congr _ _ fun p => ?_
      rw [mul_right_comm,weight_edge h S a b hs,mul_comm]
    _ = _ := by
      rw [Edges.plot_edge, bit]
      simp only [boundary_polar e F G a b hG,hσ]

theorem edge_interior (e : I ≃ Option K) (h : Rˣ) (S : Finset (I × I))
    (F G : Raw K) (f : I × I → R) (a b : I)
    (hF : singular F ≠ 0)
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hG : ∀ i j, G.eval (e i) (e j) = 0 ↔ i = a ∨ j = b)
    (hs : ∀ p ∈ S, p.1 ≠ a ∧ p.2 ≠ b) :
    ∑ p, weight h S p * edge h a b p * f p =
      2 * (h⁻¹).val - if polar G F = 0 then 1 else 0 := by
  rw [EdgePolar.polar_comm,← interior_edge e h S F G f a b hF hf hG hs]
  exact Fintype.sum_congr _ _ fun p => mul_right_comm _ _ _

end BinarySecant.EdgeSwap
