import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Boundary entries of the mixed Gram matrix

Testing a grid array against a boundary column only needs one row sum,
one column sum and the value at their crossing. The crossing conditions
for two boundary columns are elementary identities in the point group.
-/

namespace BinarySecant.EdgeAlgebra

section Geometry

variable {T D : Type*} [AddCommGroup T] {v : T → D} {Z : T}

/-- The intersection of the two pairs of directions is empty for distinct
nonopposite doubled parameters and an odd pencil. -/
theorem no_double (fiber : ∀ x y, v x = v y ↔ x = y ∨ x + y = Z)
    (odd : ∀ z, z + z ≠ Z) {r s : T}
    (hne : r + r ≠ s + s) (hop : r + r ≠ -(s + s)) (t w : T)
    (h₁ : v (t+r) = v (w+s)) (h₂ : v (t-r) = v (w-s)) : False := by
  rcases (fiber _ _).mp h₁ with h₁ | h₁ <;> rcases (fiber _ _).mp h₂ with h₂ | h₂
  · apply hne
    calc
      r+r = (t+r) - (t-r) := by abel
      _ = (w+s) - (w-s) := by rw [h₁, h₂]
      _ = s+s := by abel
  · apply odd (w-r)
    calc
      (w-r) + (w-r) = ((w+s) - (r+r)) + (w-s) := by abel
      _ = ((t+r) - (r+r)) + (w-s) := by rw [← h₁]
      _ = (t-r) + (w-s) := by abel
      _ = Z := h₂
  · apply odd (w+r)
    calc
      (w+r) + (w+r) = ((w-s) + (r+r)) + (w+s) := by abel
      _ = ((t-r) + (r+r)) + (w+s) := by rw [← h₂]
      _ = (t+r) + (w+s) := by abel
      _ = Z := h₁
  · apply hop
    calc
      r+r = ((t+r) + (w+s)) - ((t-r) + (w-s)) - (s+s) := by abel
      _ = Z - Z - (s+s) := by rw [h₁, h₂]
      _ = -(s+s) := by abel

/-- The boundary polar incidence is unchanged under exchanging parameters. -/
theorem alignment (fiber : ∀ x y, v x = v y ↔ x = y ∨ x + y = Z) (r s t w : T) :
    (v (t+r) = v (w+s) ∨ v (t-r) = v (w-s)) ↔
    (v (t+s) = v (w+r) ∨ v (t-s) = v (w-r)) := by
  simp only [fiber]
  have plus (a b : T) : t+a = w+b ↔ t-b = w-a := by
    rw [← sub_eq_zero,← sub_eq_zero (a:=t-b)]
    abel_nf
  have sm : (t+r) + (w+s) = (t+s) + (w+r) := by abel
  have dm : (t-r) + (w-s) = (t-s) + (w-r) := by abel
  rw [plus r s,plus s r,sm,dm]
  tauto

end Geometry

section Incidence

variable {D R : Type*} [CommRing R] [DecidableEq D]

/-- The boundary coefficient at a grid position. The scalar v is 1/(q+1). -/
def edge (v : R) (a b : D) (p : D × D) : R :=
  let I := if p.1 = a then (1:R) else 0
  let J := if p.2 = b then (1:R) else 0
  (I+J)*v-I*J

theorem edge_flip (v : R) (a b i j : D) :
    edge v a b (i,j) = edge v b a (j,i) := by
  unfold edge
  dsimp only
  ring

variable [Fintype D]

theorem row_sum (v : R) (hv : (Fintype.card D : R)*v=1) (a b i : D) :
    ∑ j, edge v a b (i,j) = v := by
  by_cases e : i = a
  · simp only [edge,e, ↓reduceIte, one_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    simp [nsmul_eq_mul,hv]
  · simp [edge,e]

theorem col_sum (v : R) (hv : (Fintype.card D : R)*v=1) (a b j : D) :
    ∑ i, edge v a b (i,j) = v := by
  simpa only [edge_flip v b a j] using row_sum v hv b a j

/-- A boundary functional on an arbitrary grid. On its support the weight
must be 1, so the special rows require no separate correction. -/
theorem test (v : R) (a b : D) (w X : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1) :
    ∑ p, w p * edge v a b p * X p =
      v * ((∑ j, X (a,j)) + (∑ i, X (i,b))) - X (a,b) := by
  calc
    _ = ∑ i, ∑ j, (v * ((if i = a then X (i,j) else 0) +
        (if j = b then X (i,j) else 0)) -
        (if i = a then if j = b then X (i,j) else 0 else 0)) := by
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
      by_cases h : i = a <;> by_cases k : j = b
      · rw [hw _ _ (.inl h)]
        simp only [edge,h,k,↓reduceIte]
        ring
      · rw [hw _ _ (.inl h)]
        simp only [edge,if_neg k,if_pos h]
        ring
      · rw [hw _ _ (.inr k)]
        simp only [edge,if_neg h,if_pos k]
        ring
      · simp [edge,h,k]
    _ = _ := by
      simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
      simp


/-- A graph of a permutation has all marginals equal to one. -/
theorem test_interior (v : R) (a b : D) (w X : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1)
    (hx : ∀ i, ∑ j, X (i,j) = 1) (hy : ∀ j, ∑ i, X (i,j) = 1) :
    ∑ p, w p * edge v a b p * X p = 2 * v - X (a,b) := by
  rw [test v a b w X hw,hx,hy]
  ring

/-- Distinct crossings on the boundary can share at most one direction. -/
theorem test_boundary (v : R) (hv : (Fintype.card D : R)*v=1)
    (a b c d : D) (w : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1)
    (hne : a = c → b = d → False) :
    ∑ p, w p * edge v a b p * edge v c d p =
      2 * v^2 - if a = c ∨ b = d then v else 0 := by
  rw [test v a b w (edge v c d) hw,row_sum v hv,col_sum v hv]
  have he : edge v c d (a,b) = if a = c ∨ b = d then v else 0 := by
    by_cases ha : a = c
    · have hb : b ≠ d := hne ha
      simp [edge,ha,hb]
    · by_cases hb : b = d <;> simp [edge,ha,hb]
  rw [he]
  ring

/-- The one-boundary contribution only needs equality of incidences at
the specified crossing. The two interior columns need not agree elsewhere. -/
theorem swap_mixed (v : R) (a b c d : D) (w X X' : D × D → R)
    (hw : ∀ i j, i = a ∨ j = b → w (i,j) = 1)
    (hw' : ∀ i j, i = c ∨ j = d → w (i,j) = 1)
    (hx : ∀ i, ∑ j, X (i,j) = 1) (hy : ∀ j, ∑ i, X (i,j) = 1)
    (hx' : ∀ i, ∑ j, X' (i,j) = 1) (hy' : ∀ j, ∑ i, X' (i,j) = 1)
    (hit : X (a,b) = X' (c,d)) :
    ∑ p, w p * edge v a b p * X p = ∑ p, w p * edge v c d p * X' p := by
  rw [test_interior v a b w X hw hx hy,test_interior v c d w X' hw' hx' hy',hit]

variable {T : Type*} [AddCommGroup T] {f : T → D} {Z : T}

/-- Both entries lie on the boundary. This identity uses no matrix
polarization assumption. -/
theorem swap_edge (v : R) (hv : (Fintype.card D : R)*v=1)
    (fiber : ∀ x y, f x = f y ↔ x = y ∨ x + y = Z)
    (odd : ∀ z, z + z ≠ Z) {r s : T}
    (hne : r+r ≠ s+s) (hop : r+r ≠ -(s+s)) (t u : T)
    (w : D × D → R) (hw : ∀ x y i j, i = f x ∨ j = f y → w (i,j) = 1) :
    ∑ p, w p * edge v (f (t+r)) (f (t-r)) p * edge v (f (u+s)) (f (u-s)) p =
    ∑ p, w p * edge v (f (t+s)) (f (t-s)) p * edge v (f (u+r)) (f (u-r)) p := by
  have hop' : s+s ≠ -(r+r) := fun he => hop (by rw [he,neg_neg])
  rw [test_boundary v hv _ _ _ _ w (hw _ _) (no_double fiber odd hne hop t u),
      test_boundary v hv _ _ _ _ w (hw _ _) (no_double fiber odd hne.symm hop' t u),
      if_congr (alignment fiber r s t u) rfl rfl]

end Incidence

end BinarySecant.EdgeAlgebra
