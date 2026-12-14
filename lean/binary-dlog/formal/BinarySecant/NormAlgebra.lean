import BinaryCircle.Gram

/-!
# Character moments and the weighted incidence norm

The calculation uses a finite trace fiber N mapping two-to-one to
the nonrational pairs of a pencil D. It is valid over any commutative
coefficient ring in which the indicated character differences are units.
All formulas below keep the factor q+1 on the left, so division is not
needed in the norm calculation.
-/

namespace BinarySecant.Norm

open BinaryCircle.Gram BinaryHecke.Old

variable {R D N X : Type*} [CommRing R]

section Moments

variable [Fintype N]

/-- Orthogonality on the fiber by translating the summation variable. -/
theorem vanish {a : R} {f : N → R} (τ : N ≃ N)
    (ha : IsUnit (a-1)) (hf : ∀ x, f (τ x) = f x * a) : ∑ t, f t = 0 := by
  have e : ∑ x, f (τ x) = ∑ x, f x := Fintype.sum_equiv τ _ _ (fun _ => rfl)
  simp only [hf, ← Finset.sum_mul] at e
  apply ha.mul_right_eq_zero.mp
  rw [sub_mul, one_mul, mul_comm, e, sub_self]

/-- The first moment and the two square moments of the character. -/
theorem character_sums (χ : N → Rˣ) (τ : N ≃ N) (z : Rˣ)
    (shift : ∀ t, χ (τ t) = χ t * z)
    (hu : IsUnit (z.val-1)) (hu₂ : IsUnit (z.val^2-1)) :
    (∑ t, (χ t).val) = 0 ∧ (∑ t, (χ t).val^2) = 0 ∧
      (∑ t, ((χ t)⁻¹).val^2) = 0 := by
  refine ⟨vanish τ hu (fun t => ?_), vanish τ hu₂ (fun t => ?_), ?_⟩
  · rw [shift, Units.val_mul]
  · rw [shift, Units.val_mul, mul_pow]
  · have h : IsUnit ((z⁻¹).val^2 - 1) := by
      have e : (z⁻¹).val^2 - 1 = -((z⁻¹).val^2) * (z.val^2 - 1) := by
        rw [neg_mul, mul_sub, ← mul_pow, Units.inv_mul, one_pow, mul_one, neg_sub]
      rw [e]
      exact ((z⁻¹).isUnit.pow 2).neg.mul hu₂
    apply vanish τ h
    intro t
    rw [shift, mul_inv, Units.val_mul, mul_pow]

/-- Push the character onto the pencil. A nonempty fiber at v(t)
contributes χ(t) + χ(t)⁻¹. The diagonal terms in its square sum to
zero, leaving one cross term for every parameter. -/
theorem pencil_moments [Fintype D] [DecidableEq D]
    (χ : N → Rˣ) (v : N → D) (h : D → R)
    (fiber : ∀ i, h i = ∑ t with v t = i, (χ t).val)
    (value : ∀ t, h (v t) = (χ t).val + ((χ t)⁻¹).val)
    (h₁ : (∑ t, (χ t).val) = 0) (h₂ : (∑ t, (χ t).val^2) = 0) :
    (∑ i, h i) = 0 ∧ (∑ i, h i^2) = (Fintype.card N : R) := by
  constructor
  · simp_rw [fiber]
    rw [Finset.sum_fiberwise]
    exact h₁
  · calc
      _ = ∑ i, ∑ t with v t = i, (χ t).val * h (v t) := by
        refine Fintype.sum_congr _ _ fun i => ?_
        rw [pow_two, fiber i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2, fiber i]
      _ = ∑ t, ((χ t).val^2 + 1) := by
        rw [Finset.sum_fiberwise]
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [value, mul_add, Units.mul_inv, pow_two]
      _ = _ := by simp [Finset.sum_add_distrib, h₂]

/-- Sum on the special rows indexed by the trace fiber. -/
theorem tangent_moment (χ : N → Rˣ) (v : N → D) (h : D → R)
    (τ : N → N) (z : Rˣ)
    (shift : ∀ t, χ (τ t) = χ t * z)
    (value : ∀ t, h (v t) = (χ t).val + ((χ t)⁻¹).val)
    (h₂ : (∑ t, (χ t).val^2) = 0)
    (hi : (∑ t, ((χ t)⁻¹).val^2) = 0) :
    ∑ t, (h (v t) + h (v (τ t)))^2 =
      2*(Fintype.card N : R)*(2+z.val+(z⁻¹).val) := by
  calc
    _ = ∑ t, ((1+z.val)^2*(χ t).val^2 +
          (1+(z⁻¹).val)^2*((χ t)⁻¹).val^2 + 2*(2+z.val+(z⁻¹).val)) := by
      refine Fintype.sum_congr _ _ fun t => ?_
      rw [value, value, shift, mul_inv, Units.val_mul, Units.val_mul]
      calc
        _ = (1+z.val)^2*(χ t).val^2 + (1+(z⁻¹).val)^2*((χ t)⁻¹).val^2 +
            2*((χ t).val*((χ t)⁻¹).val)*(1+z.val+(z⁻¹).val+z.val*(z⁻¹).val) := by ring
        _ = _ := by rw [Units.mul_inv, Units.mul_inv]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, h₂, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end Moments

section Grid

variable [Fintype D]

/-- Orthogonality uses only a constant row sum and a constant column
sum of each array on the pencil grid. The two constants may differ. -/
theorem against_zero (w H : D × D → R) (M : Matrix (D × D) X R) (x : X)
    (h : D → R) (a b : R)
    (hw : ∀ y, w y * H y = h y.1 + h y.2) (hh : (∑ i, h i) = 0)
    (rows : ∀ i, ∑ j, M (i,j) x = a) (cols : ∀ j, ∑ i, M (i,j) x = b) :
    against w M H x = 0 := by
  calc
    _ = ∑ y : D × D, (M y x * h y.1 + M y x * h y.2) := by
      refine Fintype.sum_congr _ _ fun y => ?_
      rw [mul_comm (w y), mul_assoc, hw, mul_add]
    _ = (∑ i, (∑ j, M (i,j) x) * h i) + ∑ j, (∑ i, M (i,j) x) * h j := by
      simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    _ = 0 := by simp only [rows, cols, ← Finset.mul_sum, hh, mul_zero, add_zero]

/-- The unweighted square of the sum of the two pencil entries. -/
theorem grid_moment (h : D → R) (hh : (∑ i, h i) = 0) :
    ∑ y : D × D, (h y.1 + h y.2)^2 =
      2 * (Fintype.card D : R) * ∑ i, h i^2 := by
  simp only [Fintype.sum_prod_type, add_sq, Finset.sum_add_distrib,
    ← Finset.mul_sum, hh, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- Restore the weight q+1 at the special pairs. The right side consists
of a sum over the entire grid and one correction on the special rows. -/
theorem weighted_moment [Fintype N] (q : R) (h : D → R) (w H : D × D → R)
    (S : N → D × D) (inj : Function.Injective S)
    (hw : ∀ y, w y * H y = h y.1 + h y.2)
    (special : ∀ t, w (S t) = q+1)
    (regular : ∀ y, y ∉ Set.range S → w y = 1) :
    (q+1) * weighted w H H = (q+1) * (∑ y : D × D, (h y.1 + h y.2)^2)
      - q * ∑ t, (h (S t).1 + h (S t).2)^2 := by
  classical
  let I := Finset.univ.image S
  let g := fun y : D × D => (h y.1 + h y.2)^2
  have pointwise (y : D × D) :
      (q+1)*(w y*H y*H y) =
        (q+1)*g y - q*(if y ∈ I then g y else 0) := by
    dsimp only [g]
    rw [← hw]
    by_cases e : y ∈ I
    · obtain ⟨t, _, he⟩ := Finset.mem_image.mp e
      rw [if_pos e, ← he, special]
      ring
    · have hn : y ∉ Set.range S := by
        rintro ⟨t, rfl⟩
        exact e (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [if_neg e, regular y hn]
      ring
  rw [weighted_apply, Finset.mul_sum]
  simp_rw [pointwise]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image inj.injOn]

end Grid

section Assembly

variable [Fintype D] [Fintype N]

/-- The norm over an arbitrary commutative ring, scaled by q+1.
The special rows are exactly the graph of τ after projection to D.
In particular this uses the actual number of trace labels, not the
number of divisor classes that they represent. -/
theorem norm_formula [DecidableEq D]
    (q : R) (χ : N → Rˣ) (v : N → D) (h : D → R)
    (τ : N ≃ N) (z : Rˣ) (w H : D × D → R)
    (card : (Fintype.card D : R) = q+1)
    (fiber : ∀ i, h i = ∑ t with v t = i, (χ t).val)
    (value : ∀ t, h (v t) = (χ t).val + ((χ t)⁻¹).val)
    (shift : ∀ t, χ (τ t) = χ t * z)
    (hu : IsUnit (z.val-1)) (hu₂ : IsUnit (z.val^2-1))
    (hw : ∀ y, w y * H y = h y.1 + h y.2)
    (inj : Function.Injective (fun t => (v t, v (τ t))))
    (special : ∀ t, w (v t, v (τ t)) = q+1)
    (regular : ∀ y, y ∉ Set.range (fun t => (v t, v (τ t))) → w y = 1) :
    (q+1) * weighted w H H = 2*(Fintype.card N : R)*(q-z.val)*(q-(z⁻¹).val) := by
  obtain ⟨h₁,h₂,hi⟩ := character_sums χ τ z shift hu hu₂
  obtain ⟨hm₁,hm₂⟩ := pencil_moments χ v h fiber value h₁ h₂
  rw [weighted_moment q h w H _ inj hw special regular, grid_moment h hm₁, hm₂, card]
  dsimp only
  rw [tangent_moment χ v h τ z shift value h₂ hi]
  calc
    _ = 2*(Fintype.card N : R)*(q-z.val)*(q-(z⁻¹).val)
        + 2*(Fintype.card N : R)*(1-z.val*(z⁻¹).val) := by ring
    _ = _ := by rw [Units.mul_inv, sub_self, mul_zero, add_zero]

end Assembly

section Projection

variable [Fintype N] [DecidableEq D]

/-- The expression on the two conjugate parameters really is a push-forward
of χ. A proof of the fiber equality is included to account for multiplicities. -/
theorem pencil_fiber (χ : N → Rˣ) (v : N → D) (σ : N → N) (w : D → R)
    (fixed : ∀ t, σ t ≠ t)
    (fiber : ∀ t s, v s = v t ↔ s = t ∨ s = σ t)
    (inverse : ∀ t, χ (σ t) = (χ t)⁻¹)
    (value : ∀ t, w (v t) = (χ t).val + ((χ t)⁻¹).val)
    (outside : ∀ i, i ∉ Set.range v → w i = 0) (i : D) :
    w i = ∑ t with v t = i, (χ t).val := by
  classical
  by_cases e : i ∈ Set.range v
  · obtain ⟨t,rfl⟩ := e
    have hs : Finset.univ.filter (fun s => v s = v t) = {t,σ t} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hs, Finset.sum_pair (fixed t).symm, inverse, value]
  · have hs : Finset.univ.filter (fun s => v s = i) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      exact fun hs => e ⟨s,hs⟩
    rw [outside i e, hs, Finset.sum_empty]

end Projection
end BinarySecant.Norm
