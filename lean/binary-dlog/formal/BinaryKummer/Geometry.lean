import BinaryKummer.GeometryBasic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Geometry of the norm-one parametrization

The algebraic identities here take place in characteristic two. The input
parameters are the two traces of a product and a quotient of unit vectors.
-/

namespace BinaryKummer.Geometry

section Tau

variable {F K U : Type*} [Field F] [Field K] [CharP K 2] [CommGroup U]

omit [CharP K 2] in
theorem unit_ne (u : U →* K) (i : U) : u i ≠ 0 := by
  have h := congrArg u (mul_inv_cancel i)
  rw [map_mul,map_one] at h
  exact left_ne_zero_of_mul_eq_one h

omit [CharP K 2] in
theorem map_tau (e : F →+* K) (x : F) : e (tau x) = tau (e x) := by
  rw [tau,map_add,map_inv₀,tau]

omit [CharP K 2] in
theorem tau_inv (x : K) : tau x⁻¹ = tau x := by
  rw [tau,inv_inv,add_comm,tau]

theorem tau_eq_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    tau x = tau y ↔ x = y ∨ x = y⁻¹ := by
  have key : x*y*(tau x + tau y) = (x+y)*(x*y+1) := by
    unfold tau
    field_simp
    ring
  rw [← CharTwo.add_eq_zero, ← mul_eq_zero_iff_left (mul_ne_zero hx hy), key, mul_eq_zero,
    CharTwo.add_eq_zero, CharTwo.add_eq_zero, ← one_div y, eq_div_iff hy]

theorem unit_sq_inj (u : U →* K) (hu : Function.Injective u) {i j : U}
    (h : i^2 = j^2) : i = j := by
  apply hu
  apply frobenius_inj K 2
  simpa only [map_pow, frobenius_def] using congrArg u h

theorem unit_tau_iff (u : U →* K) (hu : Function.Injective u) (i j : U) :
    tau (u i) = tau (u j) ↔ i = j ∨ i = j⁻¹ := by
  rw [tau_eq_iff (unit_ne u i) (unit_ne u j), ← map_inv, hu.eq_iff, hu.eq_iff]

theorem unit_pair_inj (u : U →* K) (hu : Function.Injective u) {i j a b : U}
    (h : i/j = a/b) (h' : i*j = a*b) : i = a ∧ j = b := by
  have he (x y : U) : (x/y)*(x*y) = x^2 := by
    rw [div_eq_mul_inv,mul_mul_mul_comm,inv_mul_cancel,mul_one,sq]
  have hi := unit_sq_inj u hu (show i^2 = a^2 by rw [← he i j,h,h',he])
  exact ⟨hi, mul_left_cancel (hi ▸ h' : a*j = a*b)⟩

theorem unit_trace_orbit (u : U →* K) (hu : Function.Injective u) (i j a b : U) :
    (tau (u (i/j)) = tau (u (a/b)) ∧ tau (u (i*j)) = tau (u (a*b))) ↔
      (i=a ∧ j=b) ∨ (i=a⁻¹ ∧ j=b⁻¹) ∨ (i=b ∧ j=a) ∨ (i=b⁻¹ ∧ j=a⁻¹) := by
  rw [unit_tau_iff u hu, unit_tau_iff u hu]
  constructor
  · rintro ⟨h|h,h'|h'⟩
    · exact .inl (unit_pair_inj u hu h h')
    · right; right; right
      apply unit_pair_inj u hu
      · rw [h,div_eq_mul_inv,div_inv_eq_mul,mul_comm]
      · rw [h',mul_inv_rev]
    · right; right; left
      apply unit_pair_inj u hu
      · rw [h,inv_div]
      · rw [h',mul_comm]
    · right; left
      apply unit_pair_inj u hu
      · rw [h,inv_div,div_inv_eq_mul,div_eq_mul_inv,mul_comm]
      · rw [h',mul_inv_rev,mul_comm]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl rfl,.inl rfl⟩
    · exact ⟨.inr (by rw [inv_div,div_inv_eq_mul,div_eq_mul_inv,mul_comm]),
        .inr (by rw [mul_inv_rev,mul_comm])⟩
    · exact ⟨.inr (by rw [inv_div]),.inl (mul_comm _ _)⟩
    · exact ⟨.inl (by rw [div_inv_eq_mul,div_eq_mul_inv,mul_comm]),
        .inr (by rw [mul_inv_rev])⟩

end Tau

section Trace

variable {F K U : Type*} [Field F] [Field K] [CommGroup U] {q : ℕ}
    (A : Circle F K U q)

theorem trace_map (i : U) : A.e (A.tr i) = tau (A.u i) := by
  rw [A.tr_eq,map_inv,tau]

theorem trace_inv (i : U) : A.tr i⁻¹ = A.tr i := by
  apply A.e.injective
  rw [trace_map,trace_map,map_inv,tau_inv]

theorem trace_div_swap (i a : U) : A.tr (i/a) = A.tr (a/i) := by
  rw [← inv_div,trace_inv]

theorem X_symm (c : Fˣ) (i a : U) : A.X c i a = A.X c a i := by
  rw [Circle.X,Circle.X,trace_div_swap,mul_comm i a]

/-- Inverting the second parameter exchanges the product and quotient traces. -/
theorem Y_formula (c : Fˣ) (i a : U) :
    A.Y c i a = ((c:F) * A.tr (i*a) + (c:F)⁻¹ * A.tr (i/a)) / (tau (c:F))^2 := by
  rw [Circle.Y,Circle.X,div_inv_eq_mul,div_eq_mul_inv i a]

theorem Y_symm (c : Fˣ) (i a : U) : A.Y c i a = A.Y c a i := by
  rw [Y_formula,Y_formula,trace_div_swap,mul_comm i a]

theorem X_inv (c : Fˣ) (i a : U) : A.X c i⁻¹ a = A.Y c i a := by
  rw [X_symm,← Circle.Y,Y_symm]

theorem Y_inv (c : Fˣ) (i a : U) : A.Y c i⁻¹ a = A.X c i a := by
  rw [← X_inv,inv_inv]

theorem trace_prod (i a : U) :
    A.tr i * A.tr a = A.tr (i/a) + A.tr (i*a) := by
  apply A.e.injective
  simp only [map_mul,map_add,A.tr_eq,map_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

variable [CharP K 2]

theorem trace_div_linear (i a : U) :
    A.e (A.tr (i/a)) = A.e (A.tr i) * A.u a + A.e (A.tr a) * A.u i := by
  simp only [A.tr_eq,map_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
  grind

theorem trace_div_prod (i a : U) :
    A.tr (i/a)*A.tr (i*a) = (A.tr i)^2 + (A.tr a)^2 := by
  apply A.e.injective
  have hi := unit_ne A.u i
  have ha := unit_ne A.u a
  simp only [map_pow,map_mul,map_add,A.tr_eq,map_inv,div_eq_mul_inv,
    mul_inv_rev,inv_inv]
  field_simp
  grind

variable [CharP F 2]

theorem sq_trace_sum (i a : U) :
    (A.tr i + A.tr a)^2 = A.tr (i/a) * (A.tr (i/a) + A.tr i * A.tr a) := by
  rw [CharTwo.add_sq,← trace_div_prod,trace_prod A i a]
  grind

theorem tau_ne {c : Fˣ} (hc : c ≠ 1) : tau (c:F) ≠ 0 := by
  intro h
  have he := CharTwo.add_eq_zero.mp h
  have hs := inv_mul_cancel₀ (Units.ne_zero c)
  rw [← he] at hs
  have hc' : (c:F)^2 = (1:F)^2 := by rw [sq, hs, one_pow]
  exact hc (Units.ext (frobenius_inj F 2 hc'))

omit [CharP F 2] in
theorem trace_unit_eq [Fintype F] (hcard : Fintype.card F = q) (t : Fˣ) (i : U) :
    tau (t:F) = A.tr i ↔ t = 1 ∧ i = 1 := by
  constructor
  · intro he
    have hv : A.e (t:F) ^ q = A.e (t:F) := by
      have ht := FiniteField.pow_card (t:F)
      rw [hcard] at ht
      rw [← map_pow, ht]
    have h := congrArg A.e he
    rw [map_tau,trace_map,tau_eq_iff ((map_ne_zero_iff A.e A.e.injective).mpr (Units.ne_zero t)) (unit_ne A.u i)] at h
    have hs : A.u i ^ q = A.u i := by
      rcases h with h|h
      · rw [← h,hv]
      · rw [show A.u i = (A.e (t:F))⁻¹ by rw [h,inv_inv],inv_pow,hv]
    have hi : A.u i = 1 := by
      rw [A.conj,map_inv] at hs
      apply frobenius_inj K 2
      rw [frobenius_def,frobenius_def,sq,one_pow]
      have ht := inv_mul_cancel₀ (unit_ne A.u i)
      rw [hs] at ht
      exact ht
    rw [hi,inv_one,or_self] at h
    exact ⟨Units.ext (A.e.injective (h.trans (map_one A.e).symm)),
      A.inj (hi.trans (map_one A.u).symm)⟩
  · rintro ⟨rfl,rfl⟩
    apply A.e.injective
    rw [map_tau,trace_map,map_one,Units.val_one,map_one]

end Trace

section Coordinates

variable {F K U : Type*} [Field F] [Field K] [CommGroup U] {q : ℕ}
    (A : Circle F K U q) {c : Fˣ} [CharP F 2]

/-- The two exceptional parameters read the quotient and product respectively. -/
theorem jac_c (hc : c ≠ 1) (i a : U) :
    jac c (A.X c i a) (A.Y c i a) = A.tr (i/a) := by
  have h := tau_ne hc
  rw [jac,Circle.X,Y_formula]
  field_simp
  unfold tau
  field_simp
  grind

theorem jac_cinv (hc : c ≠ 1) (i a : U) :
    jac c⁻¹ (A.X c i a) (A.Y c i a) = A.tr (i*a) := by
  have h := jac_c A hc i a⁻¹
  rw [Circle.Y,inv_inv,div_inv_eq_mul] at h
  rw [jac,Units.val_inv_eq_inv_val,div_inv_eq_mul,mul_comm (A.Y c i a),add_comm]
  rw [jac,div_eq_mul_inv,mul_comm (A.X c i a)] at h
  exact h

variable [CharP K 2]

theorem tau_c [Fintype F] (hc : c ≠ 1) (hcard : Fintype.card F = q)
    (i a : U) (t : Fˣ) :
    tau (t:F) = jac c (A.X c i a) (A.Y c i a) ↔ t=1 ∧ i=a := by
  rw [jac_c A hc,trace_unit_eq A hcard,div_eq_one]

theorem tau_cinv [Fintype F] (hc : c ≠ 1) (hcard : Fintype.card F = q)
    (i a : U) (t : Fˣ) :
    tau (t:F) = jac c⁻¹ (A.X c i a) (A.Y c i a) ↔ t=1 ∧ i=a⁻¹ := by
  rw [jac_cinv A hc,trace_unit_eq A hcard,eq_inv_iff_mul_eq_one]

theorem D_ne [Fintype F] (hc : c ≠ 1) (hcard : Fintype.card F = q)
    (i : U) : A.D c i ≠ 0 := by
  intro h
  have hn := tau_ne hc
  have he := (CharTwo.add_eq_zero.mp h).symm
  rw [div_eq_iff (pow_ne_zero 2 hn),one_mul] at he
  have he' : tau (c:F) = A.tr i := frobenius_inj F 2 he.symm
  exact hc (((trace_unit_eq A hcard c i).mp he').1)

theorem coords_eq (hc : c ≠ 1) (i a j b : U) :
    (A.X c i a=A.X c j b ∧ A.Y c i a=A.Y c j b) ↔
      (i=j ∧ a=b) ∨ (i=j⁻¹ ∧ a=b⁻¹) ∨ (i=b ∧ a=j) ∨ (i=b⁻¹ ∧ a=j⁻¹) := by
  rw [← unit_trace_orbit A.u A.inj,← trace_map,← trace_map,← trace_map,← trace_map,
    A.e.injective.eq_iff,A.e.injective.eq_iff]
  constructor
  · rintro ⟨h,h'⟩
    rw [← jac_c A hc i a, ← jac_cinv A hc i a, h,h',jac_c A hc,jac_cinv A hc]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,h'⟩
    rw [Y_formula,Y_formula,Circle.X,Circle.X,h,h']
    exact ⟨rfl,rfl⟩

end Coordinates

section Quadruples

variable {F K U : Type*} [Field F] [Field K] [CommGroup U] {q : ℕ}
    (A : Circle F K U q) {c : Fˣ} [CharP F 2] [CharP K 2]

/-- The product of the two coordinates gives a separated expression. -/
theorem xy_eq (hc : c ≠ 1) (i a : U) :
    1 + A.X c i a * A.Y c i a = A.D c i * A.D c a := by
  have h := tau_ne hc
  have h₁ := trace_prod A i a
  have h₂ := trace_div_prod A i a
  have h₃ : tau (c:F)^2 = (c:F)^2 + ((c:F)⁻¹)^2 := CharTwo.add_sq _ _
  rw [Circle.X,Y_formula,Circle.D,Circle.D]
  field_simp
  grind

theorem xy_ne [Fintype F] (hc : c ≠ 1) (hcard : Fintype.card F = q)
    (i a : U) : A.X c i a * A.Y c i a ≠ 1 := by
  have h := xy_eq A hc i a
  intro hxy
  rw [hxy,CharTwo.add_self_eq_zero] at h
  exact mul_ne_zero (D_ne A hc hcard i) (D_ne A hc hcard a) h.symm

theorem rad_swap (hc : c ≠ 1) (i a j b : U) :
    rad (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) =
    rad (A.X c i b) (A.Y c i b) (A.X c j a) (A.Y c j a) := by
  simp only [rad,xy_eq A hc]
  ac_rfl

/-- The determinant of the quotient and product traces is a symmetric
expression in the two rows and the two columns. -/
theorem trace_det (i a j b : U) :
    delta (A.tr (i/a)) (A.tr (i*a)) (A.tr (j/b)) (A.tr (j*b)) =
      A.tr i * A.tr j * A.tr (a/b) + A.tr a * A.tr b * A.tr (i/j) := by
  have hia : A.tr (i*a) = A.tr i*A.tr a + A.tr (i/a) := by rw [trace_prod]; grind
  have hjb : A.tr (j*b) = A.tr j*A.tr b + A.tr (j/b) := by rw [trace_prod]; grind
  rw [delta,hia,hjb]
  apply A.e.injective
  simp only [map_mul,map_add,trace_div_linear]
  grind

/-- Identity (7). -/
theorem delta_eq (hc : c ≠ 1) (i a j b : U) :
    tau (c:F)^2 * delta (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) =
      A.tr i * A.tr j * A.tr (a/b) + A.tr a * A.tr b * A.tr (i/j) := by
  rw [← trace_det, ← jac_c A hc i a,← jac_cinv A hc i a,
    ← jac_c A hc j b,← jac_cinv A hc j b]
  simp only [delta,jac,Units.val_inv_eq_inv_val,div_eq_mul_inv,inv_inv,tau]
  grind

theorem delta_swap (hc : c ≠ 1) (i a j b : U) :
    delta (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) =
    delta (A.X c i b) (A.Y c i b) (A.X c j a) (A.Y c j a) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (tau_ne hc))
  rw [delta_eq A hc,delta_eq A hc,trace_div_swap A a b,mul_comm (A.tr a) (A.tr b)]

theorem D_sum (hc : c ≠ 1) (i j : U) :
    tau (c:F)^2 * (A.D c i + A.D c j) =
      A.tr (i/j) * (A.tr (i/j) + A.tr i * A.tr j) := by
  have h := tau_ne hc
  rw [← sq_trace_sum,Circle.D,Circle.D]
  field_simp
  grind

theorem weight_eq (hc : c ≠ 1) (i a j b : U) :
    weight (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) +
    weight (A.X c i b) (A.Y c i b) (A.X c j a) (A.Y c j a) =
    (A.D c i + A.D c j) * (A.D c a + A.D c b) := by
  have hia := xy_eq A hc i a
  have hib := xy_eq A hc i b
  have hja := xy_eq A hc j a
  have hjb := xy_eq A hc j b
  unfold weight
  grind


/-- The two Artin-Schreier arguments differ by a value of `z²+z`.
No division is required when the common determinant is zero. -/
theorem weight_swap (hc : c ≠ 1) (i a j b : U) :
    delta (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) = 0 ∨
    ∃ w : F, (weight (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) +
        weight (A.X c i b) (A.Y c i b) (A.X c j a) (A.Y c j a)) /
      (delta (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b))^2 = w^2+w := by
  let L := delta (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b)
  let C := tau (c:F)^2
  let r := A.tr (i/j)
  let s := A.tr (a/b)
  let m := A.tr i * A.tr j
  let n := A.tr a * A.tr b
  by_cases hL : L = 0
  · exact .inl hL
  have hC : C ≠ 0 := pow_ne_zero _ (tau_ne hc)
  have hCL : C * L = m*s+n*r := delta_eq A hc i a j b
  have hr : C * (A.D c i + A.D c j) = r*(r+m) := D_sum A hc i j
  have hs : C * (A.D c a + A.D c b) = s*(s+n) := D_sum A hc a b
  refine .inr ⟨((r+m)*s)/(C*L), ?_⟩
  rw [weight_eq A hc]
  change (A.D c i + A.D c j) * (A.D c a + A.D c b) / L ^ 2 = _
  calc
    _ = ((C * (A.D c i + A.D c j)) * (C * (A.D c a + A.D c b))) /
        (C*L)^2 := by field_simp
    _ = _ := by
      rw [hr,hs]
      field_simp
      grind

end Quadruples

end BinaryKummer.Geometry
