import BinaryKummer.Counts
import Mathlib.Tactic.Ring

/-!
# The nonidentity ratio in the Kummer circle count

The proof keeps the two projective endpoints separate from the unit
sum. The correction terms in `countB` and `countE` add exactly those endpoints.
A translation in an Artin-Schreier equation then gives the required invariance,
without invoking a trace formula.
-/

namespace BinaryKummer.Nontrivial

variable {F : Type*} [Field F] [CharP F 2]

/-- The binary quadratic form whose zeros mark the boundary terms. -/
def form (z x y : F) : F := x^2 + y^2 + z*x*y

section Counting
variable [Fintype F] [DecidableEq F]

/-- Affine root count, without weighting by multiplicity. -/
def roots (A C D : F) : ℕ :=
  ∑ t : F, if A * t^2 + C * t + D = 0 then 1 else 0

/-- Number of roots on the projective line. -/
def projective (A C D : F) : ℕ :=
  roots A C D + if A = 0 then 1 else 0

omit [CharP F 2] in
private theorem linear_roots {A : F} (hA : A ≠ 0) (D : F) :
    (∑ t : F, if A * t + D = 0 then 1 else 0) = (1 : ℕ) := by
  have h (t : F) : A * t + D = 0 ↔ t = -D / A := by
    rw [eq_div_iff hA, mul_comm t A, ← add_eq_zero_iff_eq_neg]
  simp_rw [h]
  simp

private theorem binary_roots {C : F} (hC : C ≠ 0) : roots 1 C 0 = 2 := by
  have h (t : F) : (if 1 * t^2 + C * t + 0 = 0 then 1 else 0) =
      (if t = 0 then 1 else 0) + (if t = C then 1 else 0 : ℕ) := by
    rw [show 1 * t^2 + C * t + 0 = (t + C) * t by ring]
    simp only [mul_eq_zero, CharTwo.add_eq_zero]
    split_ifs <;> grind
  unfold roots
  simp_rw [h, Finset.sum_add_distrib]
  simp

/-- With no mixed term, the only root of a nonzero binary quadratic form is
double. This includes the case that the root is the point at infinity. -/
theorem mixed_zero {A D : F} (hn : ¬ (A = 0 ∧ D = 0)) : projective A 0 D = 1 := by
  by_cases hA : A = 0
  · have hD : D ≠ 0 := fun h => hn ⟨hA, h⟩
    simp [projective, roots, hA, hD]
  · rw [projective, if_neg hA, add_zero, ← linear_roots hA D]
    unfold roots
    refine Fintype.sum_bijective (fun t : F => t^2) PerfectRing.bijective_frobenius _ _ ?_
    intro t
    simp

/-- Normalize the leading coefficient without dividing by it in the
linear case. The extra projective point supplies the second root. -/
theorem normalize (A C D : F) (hC : C ≠ 0) :
    projective A C D = roots 1 C (A * D) := by
  by_cases hA : A = 0
  · rw [hA, zero_mul, binary_roots hC, projective, if_pos rfl]
    simp only [roots, zero_mul, zero_add, linear_roots hC]
  · rw [projective, if_neg hA, add_zero]
    unfold roots
    refine Fintype.sum_equiv (Equiv.mulLeft₀ A hA) _ _ ?_
    intro t
    change (if _ then 1 else 0) =
      (if 1 * (A * t)^2 + C * (A * t) + A * D = 0 then 1 else 0)
    rw [show 1 * (A * t)^2 + C * (A * t) + A * D =
          A * (A * t^2 + C * t + D) by ring]
    simp [hA]

/-- Translating a monic quadratic by `r` adds `r² + Cr` to the constant term. -/
theorem shift {C D D' r : F} (hr : D + D' = r^2 + C*r) :
    roots 1 C D = roots 1 C D' := by
  unfold roots
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ ?_
  intro t
  change (if _ then 1 else 0) =
    (if 1 * (t + r)^2 + C * (t + r) + D' = 0 then 1 else 0)
  rw [show 1 * (t + r)^2 + C * (t + r) + D' = 1 * t^2 + C * t + D by grind]

end Counting


section Form

variable {j : Fˣ} {x y x' y' : F}

/-- The two ratios `j` and `j⁻¹` coincide only for the identity ratio. -/
theorem tau_ne_zero (hj : j ≠ 1) : tau (j : F) ≠ 0 := by
  intro h
  have hh : (j : F) = (j : F)⁻¹ := CharTwo.add_eq_zero.mp h
  have hs : (j : F)^2 = 1^2 := by
    rw [sq, one_pow, ← mul_inv_cancel₀ j.ne_zero]
    exact congrArg ((j : F) * ·) hh
  exact hj (Units.ext ((frobenius_inj F 2) hs))

/-- The vanishing of a quadratic coefficient gives one of the two ratios. -/
theorem form_zero (j : Fˣ) (x x' : F) :
    form (tau (j : F)) x x' = 0 ↔ x = (j : F)*x' ∨ x' = (j : F)*x := by
  have h := mul_inv_cancel₀ j.ne_zero
  have he : form (tau (j : F)) x x' = (x + (j:F)*x') * (x + (j:F)⁻¹*x') := by
    unfold form tau
    grind
  rw [he, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]
  grind

/-- Simultaneous vanishing at zero and infinity is excluded if the mixed
coefficient is zero. -/
theorem boundary_ne (hj : j ≠ 1) (hx : x*y ≠ 1) (hx' : x'*y' ≠ 1)
    (he : tau (j:F) = delta x y x' y') :
    ¬ (form (tau (j:F)) x x' = 0 ∧ form (tau (j:F)) y y' = 0) := by
  rw [form_zero, form_zero]
  have hn := tau_ne_zero hj
  have h := mul_inv_cancel₀ j.ne_zero
  rintro ⟨ha | ha, hb | hb⟩
  · have hz : delta x y x' y' = 0 := by unfold delta; grind
    exact hn (he.trans hz)
  · have hz : delta x y x' y' = tau (j:F) * (x*y) := by
      unfold delta tau
      grind
    exact hx (mul_left_cancel₀ hn (by rw [mul_one, ← hz, ← he]))
  · have hz : delta x y x' y' = tau (j:F) * (x'*y') := by
      unfold delta tau
      grind
    exact hx' (mul_left_cancel₀ hn (by rw [mul_one, ← hz, ← he]))
  · have hz : delta x y x' y' = 0 := by unfold delta; grind
    exact hn (he.trans hz)

/-- Product of the endpoint coefficients in terms of the three invariants. -/
theorem product_identity (z x y x' y' : F) :
    form z x x' * form z y y' =
      (weight x y x' y')^2 + (z + delta x y x' y')^2 +
      z * (z + delta x y x' y') * weight x y x' y' + z^2 * rad x y x' y' := by
  unfold form weight delta rad
  grind

variable [Fintype F] [DecidableEq F]

/-- Only the product of the two endpoint coefficients, up to translation of
a monic quadratic, is needed when the mixed coefficient is nonzero. -/
theorem projective_invariant {a b a' b' : F} (hj : j ≠ 1)
    (hxy : x*y ≠ 1) (hxy' : x'*y' ≠ 1) (hab : a*b ≠ 1) (hab' : a'*b' ≠ 1)
    (hd : delta x y x' y' = delta a b a' b') (hr : rad x y x' y' = rad a b a' b') :
    projective (form (tau (j:F)) x x')
      (tau (j:F) * (tau (j:F) + delta x y x' y')) (form (tau (j:F)) y y') =
    projective (form (tau (j:F)) a a')
      (tau (j:F) * (tau (j:F) + delta a b a' b')) (form (tau (j:F)) b b') := by
  by_cases he : tau (j:F) = delta x y x' y'
  · have h1 := boundary_ne hj hxy hxy' he
    have h2 := boundary_ne hj hab hab' (he.trans hd)
    rw [← hd, ← he, CharTwo.add_self_eq_zero, mul_zero, mixed_zero h1, mixed_zero h2]
  · have hC := mul_ne_zero (tau_ne_zero hj) (mt CharTwo.add_eq_zero.mp he)
    rw [← hd, normalize _ _ _ hC, normalize _ _ _ hC]
    apply shift (r := weight x y x' y' + weight a b a' b')
    rw [product_identity, product_identity, hd, hr]
    grind

end Form


section Boundary
variable [DecidableEq F] {j : Fˣ}

/-- Both ratios can hold only at the origin. -/
theorem edge_count (hj : j ≠ 1) (x x' : F) :
    edge j x x' + edge j x' x + (if x = 0 ∧ x' = 0 then 1 else 0) =
      if form (tau (j:F)) x x' = 0 then 1 else 0 := by
  have hn := tau_ne_zero hj
  have h := mul_inv_cancel₀ j.ne_zero
  have hh : x = (j:F)*x' → x' = (j:F)*x → x = 0 ∧ x' = 0 := by
    intro h₁ h₂
    have h₃ : tau (j:F) * x = 0 := by unfold tau; grind
    have hx := (mul_eq_zero.mp h₃).resolve_left hn
    exact ⟨hx, by simp [h₂, hx]⟩
  unfold edge
  simp only [form_zero]
  split_ifs <;> grind

theorem boundary_count (hj : j ≠ 1) (x y x' y' : F) :
    countB j x y x' y' + countE x y x' y' =
      (if form (tau (j:F)) x x' = 0 then 1 else 0) +
      (if form (tau (j:F)) y y' = 0 then 1 else 0) := by
  rw [← edge_count hj, ← edge_count hj, countB, countE]
  omega
end Boundary


section Elimination

variable {j : Fˣ}

/-- Simultaneous inversion of the two equations for `s` and its inverse. -/
theorem solve_iff (hj : j ≠ 1) (s : Fˣ) (u v : F) :
    tau (s:F) = u ∧ tau ((s / j : Fˣ) : F) = v ↔
      tau (j:F) * (s:F) = v + (j:F)*u ∧
      tau (j:F) * (s:F)⁻¹ = v + (j:F)⁻¹*u := by
  have hz := tau_ne_zero hj
  rw [Units.val_div_eq_div_val]
  simp only [tau, div_eq_mul_inv, mul_inv_rev, inv_inv]
  unfold tau at hz
  constructor
  · rintro ⟨rfl, rfl⟩
    grind
  · rintro ⟨h₁, h₂⟩
    constructor <;> apply mul_left_cancel₀ hz <;> grind

theorem solve_product (j : Fˣ) (u v : F) :
    (v + (j:F)*u) * (v + (j:F)⁻¹*u) = form (tau (j:F)) u v := by
  have h := mul_inv_cancel₀ j.ne_zero
  unfold form tau
  grind

/-- If the norm condition holds, the unique solution is the quotient read
from the first row of the inverse linear system. -/
theorem unique_solution (hj : j ≠ 1) (u v : F)
    (he : form (tau (j:F)) u v = tau (j:F)^2) :
    ∃! s : Fˣ, tau (s:F) = u ∧ tau ((s / j : Fˣ) : F) = v := by
  let z := tau (j:F)
  have hz : z ≠ 0 := tau_ne_zero hj
  let a := (v + (j:F)*u) / z
  let b := (v + (j:F)⁻¹*u) / z
  have hab : a * b = 1 := by
    unfold a b
    rw [div_mul_div_comm, solve_product, he, ← sq]
    exact div_self (pow_ne_zero _ hz)
  have ha : a ≠ 0 := left_ne_zero_of_mul (hab.symm ▸ one_ne_zero)
  let s := Units.mk0 a ha
  have h₁ : z * (s:F) = v + (j:F)*u := by
    change z * ((v + (j:F)*u) / z) = _
    exact mul_div_cancel₀ _ hz
  have h₂ : z * (s:F)⁻¹ = v + (j:F)⁻¹*u := by
    change z * a⁻¹ = _
    rw [inv_eq_of_mul_eq_one_right hab]
    exact mul_div_cancel₀ _ hz
  refine ⟨s, (solve_iff hj s u v).mpr ⟨h₁, h₂⟩, ?_⟩
  intro s' hs'
  exact Units.ext (mul_left_cancel₀ hz (((solve_iff hj s' u v).mp hs').1.trans h₁.symm))

theorem solution_condition (hj : j ≠ 1) (s : Fˣ) (u v : F)
    (hs : tau (s:F) = u ∧ tau ((s / j : Fˣ) : F) = v) :
    form (tau (j:F)) u v = tau (j:F)^2 := by
  obtain ⟨h₁, h₂⟩ := (solve_iff hj s u v).mp hs
  rw [← solve_product j, ← h₁, ← h₂, mul_mul_mul_comm,
    mul_inv_cancel₀ s.ne_zero, mul_one, sq]

/-- The substitution `T=t^2` makes the eliminated equation quadratic. -/
theorem elimination (z x y x' y' : F) (t : Fˣ) :
    form z (jac t x y) (jac t x' y') = z^2 ↔
    form z x x' * ((t:F)^2)^2 + (z * (z + delta x y x' y')) * (t:F)^2 +
      form z y y' = 0 := by
  have ht := mul_inv_cancel₀ t.ne_zero
  have h : form z x x' * ((t:F)^2)^2 + z * (z + delta x y x' y') * (t:F)^2 +
      form z y y' = (t:F)^2 * (form z (jac t x y) (jac t x' y') + z^2) := by
    simp only [form, jac, div_eq_mul_inv, delta]
    grind
  rw [h, mul_eq_zero, CharTwo.add_eq_zero]
  simp [t.ne_zero]

end Elimination


section Interior
variable [Fintype F] [DecidableEq F] {j : Fˣ}

theorem fiber_count (hj : j ≠ 1) (t : Fˣ) (x y x' y' : F) :
    (∑ s : Fˣ, if solves j x y x' y' (s,t) then 1 else 0) =
      (if form (tau (j:F)) x x' * ((t:F)^2)^2 +
          (tau (j:F) * (tau (j:F) + delta x y x' y')) * (t:F)^2 +
            form (tau (j:F)) y y' = 0 then 1 else 0 : ℕ) := by
  simp only [← elimination]
  by_cases h : form (tau (j:F)) (jac t x y) (jac t x' y') = tau (j:F)^2
  · obtain ⟨s, hs, huniq⟩ := unique_solution hj _ _ h
    rw [if_pos h, Finset.sum_eq_single s]
    · exact if_pos hs
    · intro r _ hrs
      exact if_neg (fun hr => hrs (huniq r hr))
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun s _ => if_neg (fun hs => h (solution_condition hj s _ _ hs))

/-- Squaring runs over the unit group once. Adding the value at zero
then amounts to summing over the whole field. -/
theorem complete_sum (f : F → ℕ) :
    (∑ t : Fˣ, f ((t:F)^2)) + f 0 = ∑ v : F, f v := by
  have h : Function.Bijective (fun u : Fˣ => u^2) := by
    apply Finite.injective_iff_bijective.mp
    intro u v huv
    apply Units.ext
    apply frobenius_inj F 2
    have he := congrArg (fun a : Fˣ => (a:F)) huv
    simpa only [Units.val_pow_eq_pow_val, frobenius_def] using he
  rw [Fintype.sum_bijective _ h _ (fun u : Fˣ => f (u:F)) (by
    intro u; simp only [Units.val_pow_eq_pow_val])]
  rw [Fintype.sum_equiv (unitsEquivNeZero (G₀ := F)) (fun u : Fˣ => f (u:F))
    (fun u : {v : F // v ≠ 0} => f u.val) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.erase (0:F)) (fun t => by simp) f]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

/-- Eliminating the first root and adding back the affine endpoint. -/
theorem interior_count (hj : j ≠ 1) (x y x' y' : F) :
    countN j x y x' y' + (if form (tau (j:F)) y y' = 0 then 1 else 0) =
      roots (form (tau (j:F)) x x')
        (tau (j:F) * (tau (j:F) + delta x y x' y')) (form (tau (j:F)) y y') := by
  let A := form (tau (j:F)) x x'
  let C := tau (j:F) * (tau (j:F) + delta x y x' y')
  let D := form (tau (j:F)) y y'
  let f := fun v : F => (if A*v^2 + C*v + D = 0 then 1 else 0 : ℕ)
  have h0 : f 0 = (if form (tau (j:F)) y y' = 0 then 1 else 0) := by simp [f,D]
  have hc : countN j x y x' y' = ∑ t : Fˣ, f ((t:F)^2) := by
    rw [countN, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t _ => fiber_count hj t x y x' y')
  rw [hc, ← h0]
  exact complete_sum f

theorem corrected_count (hj : j ≠ 1) (x y x' y' : F) :
    countN j x y x' y' + countB j x y x' y' + countE x y x' y' =
    projective (form (tau (j:F)) x x')
      (tau (j:F) * (tau (j:F) + delta x y x' y')) (form (tau (j:F)) y y') := by
  rw [add_assoc, boundary_count hj, projective, ← interior_count hj]
  omega

/-- For a nonidentity ratio the corrected count is unchanged by any
replacement preserving `delta` and `rad`, including all endpoint cases. -/
theorem invariant {x y x' y' a b a' b' : F} (hj : j ≠ 1)
    (hxy : x*y ≠ 1) (hxy' : x'*y' ≠ 1) (hab : a*b ≠ 1) (hab' : a'*b' ≠ 1)
    (hd : delta x y x' y' = delta a b a' b') (hr : rad x y x' y' = rad a b a' b') :
    countN j x y x' y' + countB j x y x' y' + countE x y x' y' =
    countN j a b a' b' + countB j a b a' b' + countE a b a' b' := by
  rw [corrected_count hj, corrected_count hj]
  exact projective_invariant hj hxy hxy' hab hab' hd hr

end Interior

end BinaryKummer.Nontrivial

