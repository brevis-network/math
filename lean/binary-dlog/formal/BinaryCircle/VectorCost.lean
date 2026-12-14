import BinaryCircle.VectorField

/-!
# Arithmetic and comparison counts in the vector field

A count has two entries. The first counts coefficient-field operations
(addition, multiplication, negation), and the second charges one unit
per zero test or degree comparison. Each test of a disjunction is
charged both comparisons, including when the second is skipped.
The counts concern field operations, not machine instructions.
-/

namespace BinaryCircle.VectorField.Cost

open Polynomial BinaryTwo BinaryTwo.Synthetic

variable {k : Type*} [Field k]

/-- Multiplication by one coefficient costs b.length products.
Dense addition adds exactly the overlapping entries. -/
def convolution : List k → List k → ℕ
  | [], _ => 0
  | _ :: xs, ys =>
    ys.length + min ys.length (1 + (Dense.mul xs ys).length) + convolution xs ys

theorem convolution_bound (a b : List k) :
    convolution a b ≤ 2 * a.length * b.length := by
  induction a with
  | nil => simp [convolution]
  | cons x a ih =>
    rw [convolution,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

variable [DecidableEq k]

/-- Accounting for all passes of the monic reduction loop. -/
def loop : ℕ → List k → List k → ℕ → ℕ × ℕ
  | 0, _, _, _ => (0,0)
  | n+1, a, b, d =>
    let u := Dense.top a
    if u.2 = 0 ∨ u.1 < d then (0,a.length+2) else
      let t := loop n (Reduction.step a b d u) b d
      (1+b.length+min a.length (u.1-d+b.length)+t.1, a.length+2+t.2)

omit [DecidableEq k] in
theorem top_lt (a : List k) (ha : poly a ≠ 0) : (poly a).natDegree < a.length := by
  by_contra hn
  apply leadingCoeff_ne_zero.mpr ha
  rw [← coeff_natDegree,coeff_poly,List.getElem?_eq_none (le_of_not_gt hn)]
  rfl

variable {cs : List k} {d : ℕ}

theorem step_length (_hd : (poly cs).natDegree = d) (a : List k)
    (ha : poly a ≠ 0) (h : d ≤ (poly a).natDegree) :
    (Reduction.step a (cs.take (d+1)) d (Dense.top a)).length ≤ a.length := by
  have hp := top_lt a ha
  simp only [Reduction.step,Dense.add_length,List.length_append,List.length_replicate,
    Dense.scale,List.length_map,List.length_take,Dense.top_spec]
  omega

/-- A nonzero cancellation removes at least one possible leading term.
The residual zero polynomial consumes none of the remaining budget. -/
theorem step_budget (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (hp : 0 < d)
    (a : List k) (ha : poly a ≠ 0) (h : d ≤ (poly a).natDegree) :
    (poly (Reduction.step a (cs.take (d+1)) d (Dense.top a))).natDegree + 1 - d + 1 ≤
      (poly a).natDegree + 1 - d := by
  rw [Reduction.step_eq hm hd]
  by_cases hz : poly (Dense.step a cs) = 0
  · rw [hz,natDegree_zero]
    omega
  have hl := natDegree_lt_natDegree hz
    (Dense.step_drop a cs ha hm.ne_zero (hd.trans_le h))
  omega

/-- The output length never grows. The number of active passes is
bounded by the initial excess degree, irrespective of zero coefficients. -/
theorem loop_bound (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (hp : 0 < d)
    (n : ℕ) (a : List k) {N m : ℕ}
    (hN : a.length ≤ N) (hmul : (poly a).natDegree+1-d ≤ m) :
    (Reduction.aux n a (cs.take (d+1)) d).length ≤ N ∧
    (loop n a (cs.take (d+1)) d).1 ≤ (d+2+N)*m ∧
    (loop n a (cs.take (d+1)) d).2 ≤ (N+2)*(m+1) := by
  induction n generalizing a m with
  | zero => exact ⟨hN,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    rw [Reduction.aux,loop]
    by_cases ht : (Dense.top a).2 = 0 ∨ (Dense.top a).1 < d
    · rw [if_pos ht,if_pos ht]
      refine ⟨hN,Nat.zero_le _,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [if_neg ht,if_neg ht]
    simp only [Dense.top_spec,leadingCoeff_eq_zero,not_or,not_lt] at ht
    have hnext := step_budget hm hd hp a ht.1 ht.2
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨h₀,h₁,h₂⟩ := ih _ (step_length hd a ht.1 ht.2 |>.trans hN)
        (m:=m) (by omega)
      refine ⟨h₀,?_,?_⟩
      · simp only [List.length_take,Nat.mul_succ]
        omega
      · dsimp only
        rw [Nat.mul_succ]
        omega

/-- Include the initial and final degree scans around the reduction. -/
def product (x y : E cs d) : ℕ × ℕ :=
  let a := List.ofFn x.coeffs
  let b := List.ofFn y.coeffs
  let c := Dense.mul a b
  let n := (Dense.top c).1+1
  let t := loop n c (cs.take (d+1)) d
  (convolution a b+t.1, c.length+t.2+(Reduction.aux n c (cs.take (d+1)) d).length)

theorem product_bound (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (hp : 0 < d)
    (x y : E cs d) :
    (product x y).1 ≤ 5*d^2 ∧ (product x y).2 ≤ 2*d^2+6*d := by
  let a := List.ofFn x.coeffs
  let b := List.ofFn y.coeffs
  let c := Dense.mul a b
  have ha : a.length = d := List.length_ofFn
  have hb : b.length = d := List.length_ofFn
  have hconv := convolution_bound a b
  rw [ha,hb] at hconv
  have hc : c.length ≤ 2*d := by
    simpa only [ha,hb,two_mul] using Dense.mul_length a b
  have he : (poly c).natDegree+1-d ≤ d-1 := by
    rw [show poly c = repr x * repr y from Dense.mul_spec a b]
    have he := natDegree_mul_le (p:=repr x) (q:=repr y)
    have hx := repr_degree hp x
    have hy := repr_degree hp y
    omega
  obtain ⟨h₀,h₁,h₂⟩ := loop_bound hm hd hp ((Dense.top c).1+1) c hc he
  rw [Nat.sub_add_cancel hp] at h₂
  have hd' : (d+2+2*d)*(d-1) ≤ 3*d^2 := by
    have h : (d+2+2*d)*(d-1) + (d+2+2*d) = (d+2+2*d)*d := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
    nlinarith
  constructor
  · refine (Nat.add_le_add hconv (h₁.trans hd')).trans ?_
    exact le_of_eq (by ring)
  · refine (Nat.add_le_add (Nat.add_le_add hc h₂) h₀).trans ?_
    exact le_of_eq (by ring)

end BinaryCircle.VectorField.Cost
