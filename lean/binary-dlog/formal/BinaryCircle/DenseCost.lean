import BinaryCircle.VectorCost

/-!
# Cost of dense long division and Euclidean gcd

One unit is charged for a coefficient-field operation, a zero test
or a degree comparison. Field division is one operation in this model.
A scan by `top` costs one zero test per coefficient. Cancellation
reserves one multiplication per coefficient of the divisor and one
addition per coefficient of the dividend, even when trimming shortens
the lists. Loop counters, allocation, and the bit costs of scalars are
outside this count.
-/

namespace BinaryCircle.DenseCost

open BinaryTwo BinaryTwo.Synthetic Polynomial

variable {K : Type*} [Field K] [DecidableEq K] {L : ℕ}

theorem fuel (a : List K) (ha : a.length ≤ L) : (Dense.top a).1+1 ≤ L+1 := by
  rw [Dense.top_spec]
  by_cases h : poly a = 0
  · simp [h]
  have h₁ := VectorField.Cost.top_lt a h
  exact Nat.succ_le_succ (h₁.le.trans ha)

theorem trim_length (a : List K) : (Dense.trim a).length ≤ a.length := by
  rw [Dense.trim,List.length_take]
  exact min_le_right _ _

theorem step_length (a b : List K) (ha : poly a ≠ 0)
    (h : (poly b).natDegree ≤ (poly a).natDegree) :
    (Dense.step a b).length ≤ a.length := by
  have hb := Dense.trim_length b
  have hv := VectorField.Cost.top_lt a ha
  simp only [Dense.step,Dense.add_length,List.length_append,List.length_replicate,
    Dense.scale,List.length_map,Dense.top_spec]
  omega

/-- A successful pass computes both tops twice, recomputes the divisor
top for trimming, checks the three guard conditions, divides and negates,
then scales and adds. -/
def divisionLoop : ℕ → List K → List K → ℕ
  | 0,_,_ => 0
  | n+1,a,b =>
    let u := Dense.top a
    let v := Dense.top b
    if u.2 = 0 ∨ v.2 = 0 ∨ u.1 < v.1 then a.length+b.length+3
    else 3*a.length+4*b.length+5 + divisionLoop n (Dense.step a b) b

theorem division_loop_bound (n : ℕ) (a b : List K) (ha : a.length ≤ L)
    (hb : b.length ≤ L) :
    (Dense.remAux n a b).length ≤ L ∧ divisionLoop n a b ≤ 8*(L+1)*n := by
  induction n generalizing a with
  | zero => simp [Dense.remAux,divisionLoop,ha]
  | succ n ih =>
    rw [Dense.remAux,divisionLoop,Nat.mul_succ]
    by_cases ht : (Dense.top a).2=0 ∨ (Dense.top b).2=0 ∨ (Dense.top a).1 < (Dense.top b).1
    · rw [if_pos ht,if_pos ht]
      exact ⟨ha,by omega⟩
    rw [if_neg ht,if_neg ht]
    simp only [Dense.top_spec,leadingCoeff_eq_zero,not_or,not_lt] at ht
    obtain ⟨hl,hcost⟩ := ih _ ((step_length a b ht.1 ht.2.2).trans ha)
    exact ⟨hl,by omega⟩

def division (a b : List K) : ℕ :=
  let n := (Dense.top a).1+1
  a.length + divisionLoop n a b + (Dense.remAux n a b).length

theorem division_bound (a b : List K) (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (Dense.rem a b).length ≤ L ∧ division a b ≤ 10*(L+1)^2 := by
  obtain ⟨hl,hcost⟩ := division_loop_bound ((Dense.top a).1+1) a b ha hb
  refine ⟨(trim_length _).trans hl,?_⟩
  unfold division
  dsimp only
  calc
    _ ≤ L+8*(L+1)*(L+1)+L :=
      Nat.add_le_add (Nat.add_le_add ha (hcost.trans (Nat.mul_le_mul_left _ (fuel a ha)))) hl
    _ ≤ _ := by nlinarith

/-- Euclid charges the full division even when the remainder vanishes. -/
def gcdLoop : ℕ → List K → List K → ℕ
  | 0,_,_ => 0
  | n+1,a,b =>
    if (Dense.top a).2=0 then a.length+1
    else a.length+1 + division b a + gcdLoop n (Dense.rem b a) a

theorem gcd_loop_bound (n : ℕ) (a b : List K) (ha : a.length ≤ L)
    (hb : b.length ≤ L) :
    (Dense.gcdAux n a b).length ≤ L ∧ gcdLoop n a b ≤ 11*(L+1)^2*n := by
  induction n generalizing a b with
  | zero => simp [Dense.gcdAux,gcdLoop,hb]
  | succ n ih =>
    rw [Dense.gcdAux,gcdLoop,Nat.mul_succ]
    by_cases ht : (Dense.top a).2=0
    · rw [if_pos ht,if_pos ht]
      refine ⟨hb,?_⟩
      exact le_trans (show a.length+1 ≤ 11*(L+1)^2 by nlinarith) (Nat.le_add_left _ _)
    rw [if_neg ht,if_neg ht]
    obtain ⟨hl,hd⟩ := division_bound b a hb ha
    obtain ⟨hr,hcost⟩ := ih _ _ hl ha
    have hc : a.length+1 + division b a ≤ 11*(L+1)^2 := by nlinarith
    exact ⟨hr,by omega⟩

def gcd (a b : List K) : ℕ :=
  let n := (Dense.top a).1+1
  a.length + gcdLoop n a b + (Dense.gcdAux n a b).length

theorem gcd_bound (a b : List K) (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (Dense.gcd a b).length ≤ L ∧ gcd a b ≤ 13*(L+1)^3 := by
  obtain ⟨hl,hcost⟩ := gcd_loop_bound ((Dense.top a).1+1) a b ha hb
  refine ⟨(trim_length _).trans hl,?_⟩
  unfold gcd
  dsimp only
  calc
    _ ≤ L+11*(L+1)^2*(L+1)+L :=
      Nat.add_le_add (Nat.add_le_add ha (hcost.trans (Nat.mul_le_mul_left _ (fuel a ha)))) hl
    _ ≤ _ := by nlinarith [Nat.zero_le (L^3)]

end BinaryCircle.DenseCost
