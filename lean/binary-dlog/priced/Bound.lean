import QuantPT.Explicit
import QuantPT.Compiler

/-!
Explicit bounds for the projection of a typed program certificate. The
only inputs to the final estimate are its numerical trace exponent
and its program depth. No input word is evaluated in this calculation.
-/
namespace BinaryPT.Price
open StackVM

/-- A grade is the number of repeated squarings, starting at two. -/
def scale (r : ℕ) : ℕ := 2^(2^r)

theorem scale_two (r : ℕ) : 2 ≤ scale r := by
  exact (by decide : 2 ≤ (2:ℕ)^1).trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_iff.mpr (pow_pos (by decide : 0 < (2:ℕ)) r)))

theorem scale_mono {r s : ℕ} (h : r ≤ s) : scale r ≤ scale s :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem promote {x r : ℕ} (hx : x ≤ scale r) : x ≤ scale (r+1) :=
  hx.trans (scale_mono (Nat.le_succ _))

theorem scale_succ (r : ℕ) : scale (r+1) = scale r * scale r := by
  unfold scale
  rw [pow_succ 2 r, Nat.mul_two, pow_add]

theorem scale_max {x y r : ℕ} (hx : x ≤ scale r) (hy : y ≤ scale r) :
    max x y ≤ scale r := max_le hx hy

theorem scale_add {x y r : ℕ} (hx : x ≤ scale r) (hy : y ≤ scale r) :
    x + y ≤ scale (r+1) := by
  rw [scale_succ]
  exact (Nat.add_le_add hx hy).trans (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (scale_two r))

theorem scale_mul {x y r : ℕ} (hx : x ≤ scale r) (hy : y ≤ scale r) :
    x * y ≤ scale (r+1) := by
  rw [scale_succ]
  exact Nat.mul_le_mul hx hy

theorem linear {r : ℕ} (hr : 9 ≤ r) : 200 + 4*r ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem small_budget {p : Prog} {r : ℕ} (hr : 9 ≤ r) (hp : height p ≤ r) :
    (Compiled.all arithmetic p).2.1 ≤ scale r := by
  exact (compiler arithmetic arithmeticBound p).trans
    ((budget_mono hp).trans (Nat.pow_le_pow_right (by decide) (linear hr)))

theorem stackMachine_degree {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {z : ∀ i, A i} (h : P X z) (u : Arithmetic) :
    (h.stackMachine u).2.1 =
      (max h.2.1 2 + 1)*(Compiled.all u h.1).2.1 := by
  rcases h with ⟨p,n,hp⟩
  unfold P.stackMachine P.stackMachineSuffix
  simp only
  generalize Compiled.all u p = m
  rcases m with ⟨_,_,_⟩
  rfl

theorem stack_degree : stackDegree = max 5 (4 * Raw.stackEncoded.2.1) + 1 := by
  unfold stackDegree Raw.stack
  generalize Raw.stackEncoded = m
  rcases m with ⟨_,_,_⟩
  rfl

theorem finalize {r A D : ℕ} (hr : 9 ≤ r) (ha : A ≤ scale r) (hd : D ≤ scale r) :
    2 * max 2 (max 5 (4*((max A 2 + 1)*D)) + 1) + 3 ≤ scale (r+6) := by
  have h5 : 5 ≤ scale r := (by decide : 5 ≤ scale 2).trans (scale_mono (by omega))
  have h4 := (by decide : 4 ≤ 5).trans h5
  have h3 := (by decide : 3 ≤ 5).trans h5
  have h2 := scale_two r
  have h1 := (by decide : 1 ≤ 2).trans h2
  have hE := scale_mul (scale_add (scale_max ha h2) h1) (promote hd)
  have hS := scale_mul (promote (promote h4)) hE
  have ht := scale_add (scale_max (promote (promote (promote h5))) hS)
    (promote (promote (promote h1)))
  exact scale_add (scale_mul (scale_two _) (scale_max (scale_two _) ht))
    (h3.trans (scale_mono (by omega)))

theorem to_scale {r : ℕ} (hr : 9 ≤ r)
    (ha : Raw.computed.2.1 ≤ scale r) (hh : height Raw.computed.1 ≤ r) :
    K ≤ scale (r+6) := by
  unfold K
  rw [stack_degree, Raw.stackEncoded, stackMachine_degree]
  exact finalize hr ha (small_budget hr hh)

/-- Keep the logarithmic trace grade and the compiler's syntax depth separate. -/
theorem finish_log {A D r d : ℕ} (ha : A ≤ 2^r) (hd : D ≤ 2^d) :
    2 * max 2 (max 5 (4*((max A 2 + 1)*D)) + 1) + 3 ≤ 2^(r+d+5) := by
  have one : 1 ≤ (2:ℕ)^r := Nat.one_le_two_pow
  have positive : 1 ≤ (2:ℕ)^(r+d) := Nat.one_le_two_pow
  have aux : (max A 2 + 1)*D ≤ 3*2^(r+d) := by
    rw [pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) hd
  rw [pow_add _ (r+d), show (2:ℕ)^5 = 32 by decide]
  omega

theorem to_log {r h : ℕ} (ha : Raw.computed.2.1 ≤ 2^r)
    (hh : height Raw.computed.1 ≤ h) : K ≤ 2^(r + (200+4*h) + 5) := by
  unfold K
  rw [stack_degree, Raw.stackEncoded, stackMachine_degree]
  exact finish_log ha ((compiler arithmetic arithmeticBound _).trans (budget_mono hh))

end BinaryPT.Price

namespace BinaryDLP.Fixed
open BinaryPT BinaryPT.Price

theorem monotone {u v : ℕ} (h : Priced u) (le : u ≤ v) : Priced v := by
  obtain ⟨a,s,M,hM⟩ := h
  refine ⟨a,s,M,fun w => ?_⟩
  obtain ⟨j, hj, rest⟩ := hM w
  exact ⟨j,hj.trans (Nat.pow_le_pow_right (by omega) le),rest⟩

theorem priced_of_grades {r : ℕ} (hr : 9 ≤ r)
    (ha : Raw.computed.2.1 ≤ scale r) (hh : height Raw.computed.1 ≤ r) :
    Priced (scale (r+6)) :=
  monotone explicit_time (to_scale hr ha hh)

end BinaryDLP.Fixed
