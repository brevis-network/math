import BinarySecant.Grid
import BinarySecant.EdgeAlgebra
import BinarySecant.Active

/-!
# Mixed Gram entries with at least one boundary point

This file applies the boundary sum identities to the grid coordinates and
to the odd-order subgroup indices used in the comparison.
-/

namespace BinarySecant.Edges

variable {I R : Type*} [CommRing R] [DecidableEq I]

theorem as_edge (h : Rˣ) (a b : I) :
    edge h a b = EdgeAlgebra.edge (h⁻¹).val a b := by
  funext p
  simp only [edge,bit,EdgeAlgebra.edge,eq_comm,mul_comm]

variable [Fintype I]

theorem row_sum (h : Rˣ) (hh : (Fintype.card I : R) = h.val) (a b i : I) :
    ∑ j, edge h a b (i,j) = (h⁻¹).val := by
  rw [as_edge]
  exact EdgeAlgebra.row_sum _ (by rw [hh, Units.mul_inv]) a b i

theorem col_sum (h : Rˣ) (hh : (Fintype.card I : R) = h.val) (a b j : I) :
    ∑ i, edge h a b (i,j) = (h⁻¹).val := by
  rw [as_edge]
  exact EdgeAlgebra.col_sum _ (by rw [hh, Units.mul_inv]) a b j

theorem row_plot (R : Type*) [CommRing R] (σ : Equiv.Perm I) (i : I) :
    ∑ j, plot R σ (i,j) = 1 := by
  simp [plot,bit]

theorem col_plot (R : Type*) [CommRing R] (σ : Equiv.Perm I) (j : I) :
    ∑ i, plot R σ (i,j) = 1 := by
  simp [plot,bit,← Equiv.eq_symm_apply]

theorem edge_plot (h : Rˣ) (σ : Equiv.Perm I) (a b : I) :
    ∑ p, edge h a b p * plot R σ p = 2 * (h⁻¹).val - bit R (σ a) b := by
  rw [as_edge]
  simpa only [one_mul,plot] using EdgeAlgebra.test_interior (h⁻¹).val a b
    (fun _ => 1) (plot R σ) (by simp) (row_plot R σ) (col_plot R σ)

theorem plot_edge (h : Rˣ) (σ : Equiv.Perm I) (a b : I) :
    ∑ p, plot R σ p * edge h a b p = 2 * (h⁻¹).val - bit R (σ a) b := by
  simpa only [mul_comm] using edge_plot h σ a b

theorem edge_edge (h : Rˣ) (hh : (Fintype.card I : R) = h.val) (a b c d : I)
    (hne : a = c → b = d → False) :
    ∑ p, edge h a b p * edge h c d p =
      2 * (h⁻¹).val^2 - if a = c ∨ b = d then (h⁻¹).val else 0 := by
  rw [as_edge,as_edge]
  simpa only [one_mul] using EdgeAlgebra.test_boundary (h⁻¹).val
    (by rw [hh,Units.mul_inv]) a b c d (fun _ => 1) (by simp) hne

theorem edge_edge_swap (h : Rˣ) (hh : (Fintype.card I : R) = h.val)
    {T : Type*} [AddCommGroup T] {Z : T} (H : Window Z)
    (v : T → I) (fiber : ∀ x y, v x = v y ↔ x = y ∨ x+y=Z)
    (r s : Active T) (hne : r ≠ s) (hop : r ≠ -s) (t u : T) :
    ∑ p, edge h (v (t+r.val)) (v (t-r.val)) p * edge h (v (u+s.val)) (v (u-s.val)) p =
    ∑ p, edge h (v (t+s.val)) (v (t-s.val)) p * edge h (v (u+r.val)) (v (u-r.val)) p := by
  simp only [as_edge]
  simpa only [one_mul] using EdgeAlgebra.swap_edge (h⁻¹).val
    (by rw [hh,Units.mul_inv]) fiber H.add_ne_z (H.edges_ne r s hne)
      (H.edges_opp r s hop) t u (fun _ => 1) (by simp)

end BinarySecant.Edges
