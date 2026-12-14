import BinaryCircle.VectorCost
import Mathlib.Data.Nat.Size

/-!
# End-to-end counters for binary powering and inversion

The instrumented binary recursion returns the same vector as the
arithmetic implementation. It charges both a square and a multiply per
binary digit, including when the latter is skipped. The cost model
counts coefficient-field operations and comparisons on coefficients
or degrees, with one coefficient comparison per vector entry in the
zero test. Exponent arithmetic is separate from these counts.
-/

namespace BinaryCircle.VectorField.Cost

open BinaryTwo.Synthetic

variable {k : Type*} [Field k] [DecidableEq k] {cs : List k} {d : ℕ}

def binary (n : ℕ) : E cs d → E cs d → E cs d × ℕ × ℕ :=
  Nat.binaryRec (motive:=fun _ => E cs d → E cs d → E cs d × ℕ × ℕ)
    (fun y _ => (y,0,0))
    (fun b _ f y x =>
      let z := f (cond b (y*x) y) (x*x)
      let c := product x x
      let e := product y x
      (z.1,z.2.1+c.1+e.1,z.2.2+c.2+e.2)) n

theorem binary_bit {b : Bool} {n : ℕ} (hn : n = 0 → b = true) (y x : E cs d) :
    binary (Nat.bit b n) y x =
      let z := binary n (cond b (y*x) y) (x*x)
      let c := product x x
      let e := product y x
      (z.1,z.2.1+c.1+e.1,z.2.2+c.2+e.2) := by
  unfold binary
  rw [Nat.binaryRec_eq b n (Or.inr hn)]

theorem go_bit {b : Bool} {n : ℕ} (hn : n = 0 → b = true) (y x : E cs d) :
    npowBinRec.go (Nat.bit b n) y x = npowBinRec.go n (cond b (y*x) y) (x*x) := by
  unfold npowBinRec.go
  rw [Nat.binaryRec_eq b n (Or.inr hn)]

theorem binary_bound (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (hp : 0 < d)
    (n : ℕ) (y x : E cs d) :
    (binary n y x).1 = npowBinRec.go n y x ∧
    (binary n y x).2.1 ≤ n.size*(2*(5*d^2)) ∧
    (binary n y x).2.2 ≤ n.size*(2*(2*d^2+6*d)) := by
  induction n using Nat.binaryRec' generalizing x y with
  | zero => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | bit b n hn ih =>
    have hh : Nat.bit b n ≠ 0 := by
      intro h
      obtain ⟨rfl,rfl⟩ := Nat.bit_eq_zero_iff.mp h
      exact Bool.false_ne_true (hn rfl)
    obtain ⟨h₀,h₁,h₂⟩ := ih (cond b (y*x) y) (x*x)
    obtain ⟨hc,hc'⟩ := product_bound hm hd hp x x
    obtain ⟨he,he'⟩ := product_bound hm hd hp y x
    rw [binary_bit hn,go_bit hn,Nat.size_bit hh,Nat.succ_mul n.size,Nat.succ_mul n.size]
    dsimp only
    exact ⟨h₀, by omega, by omega⟩

/-- Return value, coefficient arithmetic, and comparisons. -/
def inversion (q : ℕ) (x : E cs d) : E cs d × ℕ × ℕ :=
  if x = 0 then (0,0,d) else
  let w := binary (q^d-2) 1 x
  (w.1,w.2.1,w.2.2+d)

theorem inversion_bound (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (hp : 0 < d)
    {q s : ℕ} (hq : q ≤ 2^s) (x : E cs d) :
    (inversion q x).1 = inverse q x ∧
    (inversion q x).2.1 ≤ 10*s*d^3 ∧
    (inversion q x).2.2 ≤ 4*s*d^3+12*s*d^2+d := by
  have hs : (q^d-2).size ≤ s*d := by
    rw [Nat.size_le,pow_mul]
    have hm := Nat.pow_le_pow_left hq d
    have hp : 0 < (2^s)^d := by positivity
    omega
  rw [inversion,inverse]
  split
  · exact ⟨rfl,Nat.zero_le _,Nat.le_add_left _ _⟩
  · obtain ⟨h₀,h₁,h₂⟩ := binary_bound hm hd hp (q^d-2) 1 x
    refine ⟨h₀,?_,?_⟩
    · refine (h₁.trans (Nat.mul_le_mul_right _ hs)).trans ?_
      exact le_of_eq (by ring)
    · refine (Nat.add_le_add_right (h₂.trans (Nat.mul_le_mul_right _ hs)) d).trans ?_
      exact le_of_eq (by ring)

/-- In particular, using any bit bound on the coefficient-field order
gives a cubic arithmetic bound for the actual field inverse. -/
theorem field_inverse_cost [Fintype k] [hm : Fact (poly cs).Monic]
    [Fact (Irreducible (poly cs))] [hd : Fact ((poly cs).natDegree = d)]
    {s : ℕ} (hq : Fintype.card k ≤ 2^s) (x : E cs d) :
    (inversion (Fintype.card k) x).1 = x⁻¹ ∧
    (inversion (Fintype.card k) x).2.1 ≤ 10*s*d^3 ∧
    (inversion (Fintype.card k) x).2.2 ≤ 4*s*d^3+12*s*d^2+d :=
  inversion_bound hm.out hd.out (positive (cs:=cs)) hq x

end BinaryCircle.VectorField.Cost
