import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Abs

/-! Identities for the common Fermat lift and the auxiliary point construction.
The height pairing, density bound and computation time are outside this file. -/
namespace ECIdentity.HermitianLift

section Additive
variable {R : Type*} [CommRing R]

theorem legendre (z : R) (p r d : ℕ) [Fact p.Prime] [CharP R p]
    (hd : d*2 = p^r+1) :
    (z*(z+1)^d)^2 = z*(z+1)*(z+z^(p^r+1)) := by
  rw [mul_pow, ← pow_mul, hd, pow_succ (z+1), add_pow_char_pow, one_pow, pow_succ z (p^r)]
  ring

theorem diagonal (h x : R) (p r : ℕ) [Fact p.Prime] [CharP R p] :
    (h*(x+1))^(p^r+1) - (h*(x-1))^(p^r+1) =
      2*h^(p^r+1)*(x^(p^r)+x) := by
  rw [mul_pow, mul_pow, pow_succ (x+1), pow_succ (x-1),
      add_pow_char_pow, sub_pow_char_pow, one_pow]
  ring

theorem translate (a b c f g : R) (p r : ℕ) [Fact p.Prime] [CharP R p]
    (ha : a^(p^r)+a = c) (hb : b^(p^r)+b = c)
    (hg : g^(p^r)+g = c*f) :
    (a-b+g)^(p^r)+(a-b+g) = c*f := by
  rw [add_pow_char_pow, sub_pow_char_pow]
  linear_combination ha - hb + hg

theorem unit_end {R : Type*} [Field R] (b y z t : R) (d : ℕ)
    (h : y^d - z^d = t^d*b^d) (hy : y ≠ 0) :
    (z/y)^d+(t*b/y)^d=1 := by
  rw [div_pow, div_pow, mul_pow, ← add_div, ← h]
  have hn := pow_ne_zero d hy
  rw [add_sub_cancel, div_self hn]

theorem no_one (x : R) (p r : ℕ) [Fact p.Prime] [CharP R p]
    (h2 : (2:R) ≠ 0) (hx : x^(p^r)+x=0) : x ≠ 1 ∧ x ≠ -1 := by
  constructor
  · rintro rfl
    rw [one_pow] at hx
    exact h2 (by rw [← one_add_one_eq_two]; exact hx)
  · rintro rfl
    have hn : p^r ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
    rw [← zero_sub (1:R), sub_pow_char_pow, one_pow, zero_pow hn] at hx
    apply h2
    linear_combination -hx

theorem reciprocal_twist (a b x w y : R)
    (h : a^2 = b) (g : w^2 = b) :
    (-(a*w))^2 = b^2 ∧ (a*x)^3*y = b*a*x^3*y := by
  constructor
  · rw [neg_sq, mul_pow, h, g, pow_two]
  · rw [mul_pow, show a^3 = a^2*a by ring, h]

end Additive

section Orbit
variable {A : Type*} [AddCommGroup A]

theorem twice (c x : A) : -(-x+c)+c=x := by simp

theorem orbit_period (f : A → A) (h : ℕ) (c : A)
    (e : ∀ x, (f^[h]) x = -x+c) (x : A) :
    (f^[h+h]) x = x := by
  rw [Function.iterate_add_apply, e, e]
  exact twice c x

theorem fixed_equation {f : A → A} {c x : A} {h : ℕ}
    (e : ∀ y, (f^[h]) y = -y+c) (hx : (f^[h]) x=x) : x+x=c := by
  rw [e] at hx
  calc
    _ = x+(-x+c) := congrArg (x+·) hx.symm
    _ = c := by simp

theorem trace_fixed (f : A →+ A) (x : A) (h : ℕ) (e : (f^[h]) x=x) :
    f (∑ i ∈ Finset.range h, (f^[i]) x) = ∑ i ∈ Finset.range h, (f^[i]) x := by
  rw [map_sum]
  have t := Finset.sum_range_succ' (fun i => (f^[i]) x) h
  rw [Finset.sum_range_succ, e, Function.iterate_zero_apply] at t
  apply add_right_cancel (b := x)
  rw [t]
  exact congrArg (· + x) (Finset.sum_congr rfl (fun i _ => (Function.iterate_succ_apply' f i x).symm))

end Orbit
#print axioms legendre
#print axioms diagonal
#print axioms translate
#print axioms unit_end
#print axioms no_one
#print axioms reciprocal_twist
#print axioms twice
#print axioms orbit_period
#print axioms fixed_equation
#print axioms trace_fixed

end ECIdentity.HermitianLift
