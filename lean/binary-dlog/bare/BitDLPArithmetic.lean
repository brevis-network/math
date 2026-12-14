import BitDLPStatement
import Standalone

/-!
# Binary convolution and polynomial multiplication

The bits in a finite word are extended by zero. Convolution by XOR and
AND computes each coefficient in the polynomial ring over `ZMod 2`.
-/

namespace BitDLP

open BinaryDLP (poly)

theorem poly_one : poly [true] = 1 := by simp [poly]

theorem bit_eq_iff (a b : Bool) :
    ((if a then 1 else 0 : ZMod 2) = (if b then 1 else 0)) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem add_mul_bit (s a b : Bool) :
    (if s then 1 else 0 : ZMod 2) + (if a then 1 else 0) * (if b then 1 else 0) =
      if Bool.xor s (a && b) then 1 else 0 := by
  cases s <;> cases a <;> cases b <;> decide

private theorem convolution_sum (f g : Nat → Bool) (i n : Nat) :
    (∑ j ∈ Finset.range n,
      (if f j then 1 else 0 : ZMod 2) * (if g (i-j) then 1 else 0)) =
      if (List.range n).foldl (fun s j => Bool.xor s (f j && g (i-j))) false then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, add_mul_bit]

private theorem coeff_product {p q : Polynomial (ZMod 2)} {f g : Nat → Bool}
    (hf : ∀ i, p.coeff i = if f i then 1 else 0)
    (hg : ∀ i, q.coeff i = if g i then 1 else 0) (i : Nat) :
    (p * q).coeff i = if mul f g i then 1 else 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [hf, hg]
  exact convolution_sum f g i (i+1)

theorem mul_eq (f g : Word) (i : Nat) :
    (poly f * poly g).coeff i = if mul (bit f) (bit g) i then 1 else 0 :=
  coeff_product (PublicAudit.coeffPoly f) (PublicAudit.coeffPoly g) i

theorem pow_eq (g : Word) (j i : Nat) :
    (poly g ^ j).coeff i = if pow g j i then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, ← poly_one]
    exact PublicAudit.coeffPoly [true] i
  | succ j ih =>
    rw [pow_succ, pow]
    exact coeff_product ih (PublicAudit.coeffPoly g) i

private theorem sub_bit (a b : Bool) :
    (if a then 1 else 0 : ZMod 2) - (if b then 1 else 0) =
      if Bool.xor a b then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem quotient_iff (f g : Word) (j : Nat) (h t : Word) :
    (∀ i, Bool.xor (pow g j i) (bit h i) = mul (bit f) (bit t) i) ↔
      poly g ^ j - poly h = poly f * poly t := by
  have he (i : Nat) :
      (poly g ^ j - poly h).coeff i = (poly f * poly t).coeff i ↔
        Bool.xor (pow g j i) (bit h i) = mul (bit f) (bit t) i := by
    rw [Polynomial.coeff_sub, pow_eq, PublicAudit.coeffPoly, sub_bit, mul_eq, bit_eq_iff]
    rfl
  exact ⟨fun e => Polynomial.ext fun i => (he i).mpr (e i),
    fun e i => (he i).mp (congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) e)⟩

/-- The bit relation is exactly divisibility, with no assumptions on
the modulus, word lengths or exponent. A finite quotient word suffices
because every polynomial has finite support. -/
theorem eqMod_iff (f g : Word) (j : Nat) (h : Word) :
    EqMod f g j h ↔ poly f ∣ poly g ^ j - poly h := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨poly t, (quotient_iff f g j h t).mp ht⟩
  · rintro ⟨p, hp⟩
    refine ⟨PublicAudit.digits (p.natDegree + 1) p, (quotient_iff f g j h _).mpr ?_⟩
    rw [PublicAudit.polyDigits (Nat.lt_succ_self p.natDegree), hp]

end BitDLP
