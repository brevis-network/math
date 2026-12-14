import BinarySecant.Grid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Boundary subtraction and normalization

This argument is valid under an arbitrary homomorphism of commutative
coefficient rings. An ordinary boundary incidence counts a crossing once,
but the theta sum counts the two contributions independently. At a tangent
the entire circle multiplicity is retained in the row weight instead.
-/

namespace BinarySecant.Rows

open Finset

variable {S R I T X : Type*} [CommRing S] [CommRing R] [DecidableEq I] {q : ℕ}

/-- The value entering from the theta sum is the complementary fraction
of the boundary value, using the inverse of q+1 only. -/
theorem remainder (red : S →+* R) {h : Sˣ} (hv : h.val = (q:S)+1)
    {y d : R} (hbd : (q:R)*y = ((q:R)+1)*d) :
    red (h⁻¹).val * y = y-d := by
  apply (h.isUnit.map red).mul_left_cancel
  rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul,mul_sub,hv,map_add,
    map_natCast,map_one,add_mul,one_mul,← hbd]
  ring

/-- Pointwise boundary correction, including a common point of the two
parts of the section. In the latter case d occurs twice. -/
theorem boundary_term (red : S →+* R) {h : Sˣ} (hv : h.val = (q:S)+1)
    {special : Finset (I × I)} {a : I × I} {i j : I}
    (regular : a.1=i ∨ a.2=j → a ∉ special)
    {n : ℕ} (hn : n = if a.1=i ∨ a.2=j then 1 else 0)
    {y d : R} (hbd : (q:R)*y = ((q:R)+1)*d) :
    (n:R)*y = red (weight h special a)*(red (edge h i j a)*y) +
      ((if a.1=i then d else 0) + (if a.2=j then d else 0)) := by
  have he := remainder red hv hbd
  rw [hn]
  by_cases hi : a.1=i <;> by_cases hj : a.2=j
  · have ha := regular (.inl hi)
    simp [weight,ha,edge,bit,hi,hj,mul_add,sub_mul,add_mul,he]
    ring
  · have ha := regular (.inl hi)
    simp [weight,ha,edge,bit,hi,hj,Ne.symm hj,he]
  · have ha := regular (.inr hj)
    simp [weight,ha,edge,bit,hi,hj,Ne.symm hi,he]
  · simp [weight,edge,bit,hi,hj,Ne.symm hi,Ne.symm hj]

variable [Fintype T] [Fintype X]

/-- Sum the difference by pulling its support back along the injective
boundary parametrization. No choice of an inverse parametrization occurs. -/
theorem sum_on_boundary {z : T → X} (hz : Function.Injective z)
    (f g : X → R) (c : T → R)
    (inner : ∀ x, x ∉ Set.range z → f x = g x)
    (outer : ∀ t, f (z t) = g (z t) + c t) :
    (∑ x, f x) = (∑ x, g x) + ∑ t, c t := by
  classical
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  calc
    _ = ∑ x ∈ univ.image z, (f x - g x) := by
      symm
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      rw [inner x (by simpa using hx),sub_self]
    _ = ∑ t, c t := by
      rw [sum_image hz.injOn]
      exact Fintype.sum_congr _ _ fun t => by rw [outer,add_sub_cancel_left]

/-- The circle row separates into a weighted grid row and two boundary
sums. Only incidences, multiplicities and the boundary equation enter. -/
theorem split_sum (red : S →+* R) {h : Sˣ} (hv : h.val = (q:S)+1)
    {special : Finset (I × I)} {a : I × I}
    (f g : T → I) {z : T → X} (hz : Function.Injective z)
    {n : X → ℕ} {M : X → S} {p : X → R} {d : T → R}
    (outer : ∀ t, M (z t) = edge h (f t) (g t) a)
    (regular : ∀ t, a.1=f t ∨ a.2=g t → a ∉ special)
    (hn : ∀ t, n (z t) = if a.1=f t ∨ a.2=g t then 1 else 0)
    (hbd : ∀ t, (q:R)*p (z t) = ((q:R)+1)*d t)
    (inner : ∀ x, x ∉ Set.range z → (n x:S) = weight h special a * M x) :
    (∑ x, (n x:R)*p x) =
      red (weight h special a) * (∑ x, red (M x)*p x) +
      ((∑ t, if a.1=f t then d t else 0) + ∑ t, if a.2=g t then d t else 0) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_on_boundary hz _ _ _ ?_ ?_
  · intro x hx
    have he := congrArg red (inner x hx)
    rw [map_natCast,map_mul] at he
    rw [he,mul_assoc]
  · intro t
    rw [outer]
    exact boundary_term red hv (regular t) (hn t) (hbd t)

omit [Fintype T] [Fintype X] in
/-- Remove the boundary terms and cancel the row weight. The only
possible weights are 1 and q+1, both units in both rings. -/
theorem cancel (red : S →+* R) (h : Sˣ) (special : Finset (I × I)) (a : I × I)
    (w : I → S) (value d first second : R)
    (he : red (weight h special a) * value + (first + second) =
      first + d * red (w a.1) + (second + d * red (w a.2))) :
    value = d * red (height h special w a) := by
  have hu : IsUnit (weight h special a) := by
    by_cases hx : a ∈ special
    · rw [weight,if_pos hx]
      exact h.isUnit
    · rw [weight,if_neg hx]
      exact isUnit_one
  apply (hu.map red).mul_left_cancel
  rw [mul_left_comm (red (weight h special a)) d,← map_mul,weight_mul_height,map_add]
  apply add_right_cancel (b:=first+second)
  rw [he]
  ring

end BinarySecant.Rows
