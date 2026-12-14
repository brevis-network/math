import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quotient coordinates on the ordinary binary model

This file checks the coordinate algebra over any field of characteristic
two. The geometric inputs to the Lang equation are the ordinary affine
curve equations and the chord slope for adding the marked point. The
even step is a degree-two map on affine coordinates. For the odd step
the sum expression for the abscissa and its product expression are
specified separately. Identifying the quotient as an isogeny and
obtaining the kernel from a curve are geometric steps outside this file.
-/

namespace BinaryHecke.EvenCoordinates

variable {K : Type*} [Field K] [CharP K 2] {x y A C : K}

/-- We use C equal to the square root of the constant coefficient. -/
def onCurve (A C x y : K) : Prop := y^2 + x*y = x^3 + A*x^2 + C^2

/-- The symmetric biquadratic equation for a translated abscissa. -/
def translate (C a x z : K) : K :=
  x^2*z^2 + a^2*(x^2+z^2) + a*x*z + C^2

theorem translated_product {a w z r : K}
    (h : onCurve A C x y) (hQ : onCurve A C a w) (hne : x+a ≠ 0)
    (hr : r*(x+a) = y+w) (hz : z = r^2+r+x+a+A) :
    x*z = a*r^2+a*(a+A)+w := by
  unfold onCurve at h hQ
  apply mul_left_cancel₀ hne
  calc
    _ = a*r^2*(x+a) + (r*(x+a))^2 + x*(r*(x+a)) + x*(x+a)*(x+a+A) := by
      rw [hz]
      grind
    _ = _ := by
      rw [hr,CharTwo.add_sq]
      grind

theorem symmetric_equation {a w z r : K}
    (h : onCurve A C x y) (hQ : onCurve A C a w) (hne : x+a ≠ 0)
    (hr : r*(x+a) = y+w) (hz : z = r^2+r+x+a+A) :
    translate C a x z = 0 := by
  have hp := translated_product h hQ hne hr hz
  have hs : x + z = r^2+r+(a+A) := by rw [hz]; grind
  unfold onCurve at hQ
  unfold translate
  rw [← mul_pow, ← CharTwo.add_sq, mul_assoc a, hp, hs]
  grind

/-- The abscissa of a Lang point is a root of a sparse polynomial. -/
theorem lang_polynomial {a w r : K} (q : ℕ)
    (h : onCurve A C x y) (hQ : onCurve A C a w) (hne : x+a ≠ 0)
    (hr : r*(x+a) = y+w) (hz : x^q = r^2+r+x+a+A) :
    x^(2*q+2) + a^2*(x^2+x^(2*q)) + a*x^(q+1) + C^2 = 0 := by
  have hs := symmetric_equation h hQ hne hr hz
  unfold translate at hs
  rw [pow_add,pow_succ,Nat.mul_comm 2 q,pow_mul]
  convert hs using 1
  ring

theorem complete_square (hx : x ≠ 0) (h : onCurve A C x y) :
    ((y+C)/x)^2 + (y+C)/x = x+C/x+A := by
  unfold onCurve at h
  rw [div_pow,CharTwo.add_sq]
  field_simp
  grind

/-- One separable step with the nonzero point of order two in the kernel.
The displayed affine formula also covers an image abscissa equal to zero. -/
theorem even_step (hx : x ≠ 0) (h : onCurve A C x y)
    (c : K) (hc : c^2 = C) :
    onCurve A c (x+C/x) ((x+C/x)*((y+C)/x)+x) := by
  let u := x+C/x
  let l := (y+C)/x
  have hl : l^2 + l = u+A := complete_square hx h
  have hx' : x^2 + u*x = C := by
    unfold u
    rw [add_mul,div_mul_cancel₀ _ hx,sq,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  change (u*l+x)^2 + u*(u*l+x) = u^3 + A*u^2 + c^2
  calc
    _ = u^2*(l^2+l) + (x^2+u*x) := by rw [CharTwo.add_sq]; ring
    _ = _ := by rw [hl,hx',hc]; ring

/-- Away from the poles, equal images of the degree-two abscissa map
come from equal abscissae or translation by the two-torsion point. -/
theorem even_fibre {v : K} (hx : x ≠ 0) (hv : v ≠ 0) :
    x+C/x = v+C/v ↔ x = v ∨ x*v = C := by
  have h : x*v*(x+C/x + (v+C/v)) = (x+v)*(x*v+C) := by
    field_simp
    ring
  rw [← CharTwo.add_eq_zero,← mul_eq_zero_iff_left (mul_ne_zero hx hv),
    h,mul_eq_zero,CharTwo.add_eq_zero,CharTwo.add_eq_zero]

/-- A nonzero target abscissa admits the two distinct candidates x and
x+u. This verifies the separable quadratic used to find the lifts. -/
theorem even_preimage {u v c : K} (hu : u ≠ 0) (hC : C ≠ 0)
    (hc : c^2 = C) (ht : onCurve A c u v) (hx : x^2+u*x=C) :
    let w := x*((v+x)/u) + C
    x ≠ 0 ∧ x + C/x = u ∧
    (x+u)^2+u*(x+u) = C ∧ x+u ≠ x ∧
    onCurve A C x w ∧ u*((w+C)/x)+x = v := by
  have hn : x ≠ 0 := by intro h0; simp [h0] at hx; exact hC hx.symm
  have hu' : x+C/x = u := by
    apply mul_right_cancel₀ hn
    rw [add_mul,div_mul_cancel₀ _ hn,← hx]
    grind
  let l := (v+x)/u
  have hl : l^2+l = u+A := by
    unfold onCurve at ht
    unfold l
    rw [div_pow,CharTwo.add_sq]
    field_simp
    grind
  have hl' : x^2*(l^2+l) + C^2 + x*C = x^3 + A*x^2 + C^2 := by
    rw [hl, ← hx]
    grind
  refine ⟨hn,hu',?_,?_,?_,?_⟩
  · rw [CharTwo.add_sq]
    grind
  · exact fun h => hu (add_eq_left.mp h)
  · change (x*l+C)^2+x*(x*l+C) = _
    rw [CharTwo.add_sq]
    convert hl' using 1
    ring
  · change u*((x*l+C+C)/x)+x=v
    rw [CharTwo.add_cancel_right,mul_div_cancel_left₀ _ hn]
    unfold l
    rw [mul_div_cancel₀ _ hu,CharTwo.add_cancel_right]

section Odd

variable {ι : Type*} [Fintype ι]

/-- For an odd subgroup the indices represent its pairs of nonzero
opposite points, and t contains their abscissae. -/
def sumX (t : ι → K) (x : K) : K := x + ∑ i, t i*x/(x+t i)^2

def correction (t : ι → K) (x : K) : K := ∑ i, t i/(x+t i)

theorem correction_spec (t : ι → K) (x : K) :
    sumX t x = x + (correction t x)^2 + correction t x := by
  unfold sumX correction
  rw [CharTwo.sum_sq, add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x + t i = 0
  · simp [h]
  · field_simp
    grind

/-- The reciprocal formula is separate from the additive one. -/
def productX (t : ι → K) (C x : K) : K :=
  x * ∏ i, ((x+C/t i)/(x+t i))^2

omit [CharP K 2] in
theorem product_reciprocal (t : ι → K) (hx : x ≠ 0)
    (ht : ∀ i, t i ≠ 0) (h₁ : ∀ i, x + t i ≠ 0) (h₂ : ∀ i, C/x + t i ≠ 0) :
    productX t C x * productX t C (C/x) = C * ∏ i, C^2/(t i)^4 := by
  unfold productX
  rw [mul_mul_mul_comm, mul_div_cancel₀ _ hx, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi := ht i
  have he : (x+C/t i)*(C/x+C/t i) = (C/(t i)^2)*((x+t i)*(C/x+t i)) := by
    field_simp
    ring
  have hn := mul_ne_zero (h₁ i) (h₂ i)
  rw [← mul_pow, div_mul_div_comm, (div_eq_iff hn).mpr he,div_pow,← pow_mul]

/-- The ordinary equation is preserved by the odd quotient coordinates
from its reciprocal product formula. -/
theorem odd_step (t : ι → K) (hx : x ≠ 0) (h : onCurve A C x y)
    {c : K} (hp : sumX t x * sumX t (C/x) = c) :
    onCurve A c (sumX t x)
      (sumX t x * ((y+C)/x + correction t x + correction t (C/x)) + c) := by
  let u := sumX t x
  let v := sumX t (C/x)
  let l := (y+C)/x + correction t x + correction t (C/x)
  have hl : l^2 + l = u+v+A := by
    unfold l u v
    rw [CharTwo.add_sq,CharTwo.add_sq,correction_spec,correction_spec]
    have hh := complete_square hx h
    grind
  have hc : u*v=c := hp
  change (u*l+c)^2 + u*(u*l+c) = u^3+A*u^2+c^2
  calc
    _ = u^2*(l^2+l)+c^2+u*c := by rw [CharTwo.add_sq]; ring
    _ = _ := by rw [hl,← hc]; grind

end Odd

end BinaryHecke.EvenCoordinates
