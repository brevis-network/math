import BinaryLog.PrimePower

/-!
# Number of comparisons in the small-prime logarithm table

Instrumented versions of the generator and digit searches return the
same answers as the original functions. We charge one predicate test
per visited list entry. For the table bound we charge a fresh generator
search in each output row. This is a comparison count, excluding the
cost of modular arithmetic and of evaluating powers in the field.
-/

namespace BinaryLog.PrimePower

variable {S M B n : ℕ} {I K : Type*}

/-- Total number of digits over all prime powers. -/
def Factors.digits : {m : ℕ} → Factors m → ℕ
  | _, .nil => 0
  | _, .cons (e := e) _ _ _ t => e + t.digits

theorem Factors.digits_pow (f : Factors S) : 2^f.digits ≤ S := by
  induction f with
  | nil => simp [Factors.digits]
  | cons hp _ _ t ih =>
    rw [Factors.digits,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le _) ih

theorem Factors.digits_lt (f : Factors S) (hs : S < 2^n) : f.digits < n :=
  (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ) < 2)).mp (f.digits_pow.trans_lt hs)

section Search
variable {α : Type*}

/-- A left-to-right search with a count of visited entries. -/
def measuredFind (p : α → Bool) : List α → Option α × ℕ
  | [] => (none,0)
  | i :: is =>
    if p i then (some i,1)
    else
      let z := measuredFind p is
      (z.1,z.2+1)

theorem measuredFind_spec (p : α → Bool) (is : List α) :
    (measuredFind p is).1 = is.find? p ∧ (measuredFind p is).2 ≤ is.length := by
  induction is with
  | nil => simp [measuredFind]
  | cons i is ih =>
    cases he : p i <;> simp [measuredFind,he,ih.1,ih.2]

end Search

variable [Field K] [DecidableEq K]

/-- Count the tests of candidate digits at all levels of the recursion. -/
def measuredSolve (p : ℕ) : ℕ → K → K → ℕ × ℕ
  | 0, _, _ => (0,0)
  | e+1, g, x =>
    let t := measuredSolve p e (g^p) (x^p)
    let z := measuredFind (fun i => decide (g ^ (t.1+p^e*i) = x)) (List.range p)
    (t.1 + p^e*z.1.getD 0,t.2+z.2)

theorem measuredSolve_spec (p e : ℕ) (g x : K) :
    (measuredSolve p e g x).1 = solve p e g x ∧
      (measuredSolve p e g x).2 ≤ e*p := by
  induction e generalizing g x with
  | zero => simp [measuredSolve,solve]
  | succ e ih =>
    obtain ⟨ha,hb⟩ := ih (g^p) (x^p)
    obtain ⟨h₁,h₂⟩ := measuredFind_spec
      (fun i => decide (g^(solve p e (g^p) (x^p)+p^e*i) = x)) (List.range p)
    rw [List.length_range] at h₂
    simp only [measuredSolve,solve,nextDigit,ha,h₁,Nat.succ_mul]
    exact ⟨trivial,Nat.add_le_add hb h₂⟩

def measuredGenerator (A : I → K) (M p e : ℕ) (is : List I) : K × ℕ :=
  let good := fun i => decide ((A i ^ (M / p^e)) ^ (p^(e-1)) ≠ 1)
  let z := measuredFind good is
  ((z.1.map (fun i => A i ^ (M / p^e))).getD 1,z.2)

theorem measuredGenerator_spec (A : I → K) (M p e : ℕ) (is : List I) :
    (measuredGenerator A M p e is).1 = generator A M p e is ∧
      (measuredGenerator A M p e is).2 ≤ is.length := by
  obtain ⟨h₁,h₂⟩ := measuredFind_spec
    (fun i => decide ((A i ^ (M / p^e)) ^ (p^(e-1)) ≠ 1)) is
  simp only [measuredGenerator,generator,h₁]
  exact ⟨trivial,h₂⟩

/-- A count for one row, with no reuse of previously computed generators. -/
def measuredTable (A : I → K) (M : ℕ) : (S : ℕ) → Factors S → List I → I → ℕ × ℕ
  | _, .nil, _, _ => (0,0)
  | _, .cons (p := p) (e := e) _ _ hc tail, is, i =>
    let x := measuredGenerator A M p e is
    let u := measuredSolve p e x.1 (A i ^ (M/p^e))
    let v := measuredTable A M _ tail is i
    ((Nat.chineseRemainder hc u.1 v.1).val,x.2+u.2+v.2)

theorem measuredTable_spec (A : I → K) (M : ℕ) (f : Factors S)
    (hb : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ B) (is : List I) (i : I) :
    (measuredTable A M S f is i).1 = table A M S f is i ∧
      (measuredTable A M S f is i).2 ≤ f.digits*(is.length+B) := by
  induction f with
  | nil => simp [measuredTable,table,Factors.digits]
  | @cons p e m hp he hc t ih =>
    have hpe := hb p hp ((dvd_pow_self _ he.ne').trans (dvd_mul_right _ m))
    have ht : ∀ j : ℕ, j.Prime → j ∣ m → j ≤ B :=
      fun j hj hd => hb j hj (hd.trans (dvd_mul_left _ _))
    obtain ⟨ha,hb'⟩ := ih ht
    obtain ⟨hx,hx'⟩ := measuredGenerator_spec A M p e is
    obtain ⟨hu,hu'⟩ := measuredSolve_spec p e (generator A M p e is) (A i ^ (M/p^e))
    simp only [measuredTable,hx,table,combine,Factors.digits,Nat.add_mul]
    refine ⟨by rw [hx,hu,ha],Nat.add_le_add ?_ hb'⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add (hx'.trans (Nat.le_mul_of_pos_left _ he))
      (hu'.trans (Nat.mul_le_mul_left _ hpe))

/-- A complete output list costs at most its length times the bit length
times the sum of the input list length and the largest possible prime. -/
theorem measuredTable_total (A : I → K) (M : ℕ) (f : Factors S) (hs : S < 2^n)
    (hb : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ B) (is rows : List I) :
    (rows.map (fun i => (measuredTable A M S f is i).2)).sum ≤
      rows.length * (n*(is.length+B)) := by
  let cs := rows.map (fun i => (measuredTable A M S f is i).2)
  have h (x) (hx : x ∈ cs) : x ≤ n*(is.length+B) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (measuredTable_spec A M f hb is i).2.trans
      (Nat.mul_le_mul_right _ (f.digits_lt hs).le)
  simpa only [cs,List.length_map,smul_eq_mul] using cs.sum_le_card_nsmul _ h

end BinaryLog.PrimePower
