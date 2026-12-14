import BinarySecant.NormAlgebra
import BinarySecant.Edges

/-!
# Scaled norm of the common vector on a single secant grid

The trace fiber carries a fixed-point-free involution σ and a shift τ.
The sign of the character is chosen so that shifting by minus the
marked point multiplies χ by u². Both sums take place in the given
coefficient ring, including when it is a ring of square modulus.
-/

namespace BinarySecant.Norm

open BinaryHecke.Old

variable {N I R : Type*} [CommRing R] [Fintype N] [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- On a nonrational pair, push-forward of the character is its sum
with its reciprocal. Each label is counted exactly once. -/
theorem conjugates (χ : N → Rˣ) (v : N → I) (σ : N → N) (w : I → R)
    (fixed : ∀ t, σ t ≠ t)
    (pair : ∀ t s, v s = v t ↔ s = t ∨ s = σ t)
    (inverse : ∀ t, χ (σ t) = (χ t)⁻¹)
    (fiber : ∀ i, w i = ∑ t with v t = i, (χ t).val) (t : N) :
    w (v t) = (χ t).val + ((χ t)⁻¹).val := by
  classical
  have hs : Finset.univ.filter (fun s => v s = v t) = {t,σ t} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pair,
      Finset.mem_insert, Finset.mem_singleton]
  rw [fiber, hs, Finset.sum_pair (fixed t).symm, inverse]

/-- Scaled norm and the zero-sum identity used in every column pairing.
The two unit differences concern the actual lift in the coefficient ring. -/
theorem on_grid (q : ℕ) (h u : Rˣ) (χ : N → Rˣ) (v : N → I) (σ : N → N)
    (τ : Equiv.Perm N) (w : I → R) (S : Finset (I × I))
    (hh : h.val = (q:R)+1) (card : Fintype.card I = q+1)
    (hu : IsUnit (u.val^2-1)) (hu₄ : IsUnit (u.val^4-1))
    (fixed : ∀ t, σ t ≠ t)
    (pair : ∀ t s, v s = v t ↔ s = t ∨ s = σ t)
    (inverse : ∀ t, χ (σ t) = (χ t)⁻¹)
    (shift : ∀ t, χ (τ t) = χ t * u^2)
    (fiber : ∀ i, w i = ∑ t with v t = i, (χ t).val)
    (inj : Function.Injective (fun t => (v t, v (τ t))))
    (special : S = Finset.univ.image (fun t => (v t, v (τ t)))) :
    ((q:R)+1) * weighted (weight h S) (height h S w) (height h S w) =
      2*(Fintype.card N : R)*((q:R)-u.val^2)*((q:R)-(u⁻¹).val^2) ∧
    (∑ i, w i) = 0 := by
  have value := conjugates χ v σ w fixed pair inverse fiber
  have uz : IsUnit ((u^2).val-1) := by rwa [Units.val_pow_eq_pow_val]
  have uz₂ : IsUnit ((u^2).val^2-1) := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
    exact hu₄
  constructor
  · have hs (t : N) : weight h S (v t, v (τ t)) = (q:R)+1 := by
      have ht : (v t, v (τ t)) ∈ S := by
        rw [special]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [weight, if_pos ht, hh]
    have hr (y : I × I) (hy : y ∉ Set.range (fun t => (v t, v (τ t)))) :
        weight h S y = 1 := by
      have hn : y ∉ S := by
        rw [special]
        intro e
        obtain ⟨t,_,he⟩ := Finset.mem_image.mp e
        exact hy ⟨t,he⟩
      rw [weight, if_neg hn]
    have hc : (Fintype.card I : R) = (q:R)+1 := by rw [card,Nat.cast_add,Nat.cast_one]
    have e := norm_formula (q:R) χ v w τ (u^2) _ _ hc fiber value shift uz uz₂
      (weight_mul_height h S w) inj hs hr
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at e
    exact e
  · obtain ⟨h₁,h₂,_⟩ := character_sums χ τ (u^2) shift uz uz₂
    exact (pencil_moments χ v w fiber value h₁ h₂).1


open BinaryCircle.Gram

variable {X : Type*} (h : Rˣ) (S : Finset (I × I)) (w : I → R)
    (M : Matrix (I × I) X R) (x : X)

/-- A graph of a projectivity has unit sums in both directions. -/
theorem against_plot (hw : (∑ i, w i) = 0)
    (π : Equiv.Perm I) (hp : ∀ a, M a x = plot R π a) :
    against (weight h S) M (height h S w) x = 0 := by
  refine against_zero _ _ M x w 1 1 (weight_mul_height h S w) hw ?_ ?_
  · intro i
    simp only [hp, Edges.row_plot]
  · intro j
    simp only [hp, Edges.col_plot]

/-- Subtracting the two boundary contributions gives constant sums
equal to 1/(q+1) in both directions. -/
theorem against_edge (hw : (∑ i, w i) = 0)
    (hh : (Fintype.card I : R) = h.val)
    (i j : I) (he : ∀ a, M a x = edge h i j a) :
    against (weight h S) M (height h S w) x = 0 := by
  refine against_zero _ _ M x w (h⁻¹).val (h⁻¹).val (weight_mul_height h S w) hw ?_ ?_
  · intro a
    simp only [he, Edges.row_sum h hh]
  · intro b
    simp only [he, Edges.col_sum h hh]

/-- The common vector is orthogonal to each column, over the full
coefficient ring, with no constraints on the rank of the matrix. -/
theorem orthogonal (hw : (∑ i, w i) = 0)
    (hh : (Fintype.card I : R) = h.val)
    (columns : ∀ y, (∃ π, ∀ a, M a y = plot R π a) ∨
      ∃ i j, ∀ a, M a y = edge h i j a) :
    ∀ y, against (weight h S) M (height h S w) y = 0 := by
  intro y
  rcases columns y with ⟨π,hp⟩ | ⟨i,j,he⟩
  · exact against_plot h S w M y hw π hp
  · exact against_edge h S w M y hw hh i j he

end BinarySecant.Norm
