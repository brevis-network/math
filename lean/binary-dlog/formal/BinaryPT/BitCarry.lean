import BinaryPT.BitCarryCore

/-!
# Correctness of binary stack addition and truncated subtraction

The inputs may contain high zero digits. The column invariant tracks the
final borrow even for a negative difference, when the low result bits
will be discarded. Normalization removes all high zeros in one pass
over the reversed word.
-/

namespace BinaryPT.StackVM.BitCarry

/-- Numerical interpretation of a little-endian word, including padding. -/
def value : Word → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (value bs)

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, value, ih]

/-- Removing high zeros and reversing back produces the canonical word. -/
theorem normalize (xs : Word) :
    (xs.reverse.dropWhile (!·)).reverse = (value xs).bits := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.dropWhile_append, value]
    split
    next h =>
      have he := congrArg List.length ih
      rw [List.isEmpty_iff.mp h, List.reverse_nil, List.length_nil, Nat.size_eq_bits_len] at he
      rw [Nat.size_eq_zero.mp he.symm]
      cases x <;> rfl
    next h =>
      have hn : value xs ≠ 0 := by
        intro hzero
        apply h
        rw [hzero, Nat.zero_bits] at ih
        exact List.isEmpty_iff.mpr (List.reverse_eq_nil_iff.mp ih)
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih,
        Nat.bits_append_bit _ _ fun hz => (hn hz).elim]

private theorem add_column (x y c : Bool) :
    x.toNat + y.toNat + c.toNat =
      (digit false x y c).toNat + 2 * (carry false x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

private theorem sub_column (x y c : Bool) :
    x.toNat + 2 * (carry true x y c).toNat =
      y.toNat + c.toNat + (digit true x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- For a negative difference only the outgoing borrow matters. -/
private def Spec (sub : Bool) (a b : ℕ) (c : Bool) (r : Word × Bool) : Prop :=
  if sub then
    if r.2 then a < b + c.toNat else a = b + c.toNat + value r.1
  else a + b + c.toNat = value (r.1 ++ [r.2])

private theorem column (sub x y c : Bool) (a b : ℕ) (r : Word × Bool)
    (ih : Spec sub a b (carry sub x y c) r) :
    Spec sub (Nat.bit x a) (Nat.bit y b) c (digit sub x y c :: r.1, r.2) := by
  cases sub with
  | false =>
    have h := add_column x y c
    simp only [Spec, Bool.false_eq_true, if_false, List.cons_append, value, Nat.bit_val] at ih ⊢
    omega
  | true =>
    have h := sub_column x y c
    have hd := Bool.toNat_le (digit true x y c)
    cases he : r.2 <;>
      simp only [Spec, he, Bool.false_eq_true, if_false, if_true, value, Nat.bit_val] at ih ⊢ <;>
      omega

private theorem raw_spec (sub : Bool) (xs ys : Word) (c : Bool) :
    Spec sub (value xs) (value ys) c (raw sub xs ys c) := by
  induction xs, ys, c using raw.induct sub with
  | case1 c =>
    rw [raw]
    cases sub <;> cases c <;>
      simp only [Spec, Bool.false_eq_true, if_false, if_true] <;> decide
  | case2 x xs c ih =>
    rw [raw]
    exact column sub x false c (value xs) 0 _ ih
  | case3 y ys c ih =>
    rw [raw]
    exact column sub false y c 0 (value ys) _ ih
  | case4 x xs y ys c ih =>
    rw [raw]
    exact column sub x y c (value xs) (value ys) _ ih

theorem borrow (x y : ℕ) :
    (raw true x.bits y.bits false).2 = decide (x < y) := by
  have h := raw_spec true x.bits y.bits false
  simp only [Spec, value_bits, if_true, Bool.toNat_false, Nat.add_zero] at h
  split at h
  next he => rw [he, decide_eq_true h]
  next he => rw [Bool.eq_false_iff.mpr he, decide_eq_false (by omega)]

theorem correct_words (sub : Bool) (xs ys : Word) :
    let r := raw sub xs ys false
    (finish sub r.2 r.1.reverse).reverse =
      (if sub then value xs - value ys else value xs + value ys).bits := by
  have h := raw_spec sub xs ys false
  dsimp only
  cases sub with
  | false =>
    simp only [Spec, Bool.false_eq_true, if_false, Bool.toNat_false, Nat.add_zero] at h ⊢
    rw [h, ← normalize, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases (raw false xs ys false).2 <;> rfl
  | true =>
    simp only [Spec, if_true, Bool.toNat_false, Nat.add_zero] at h ⊢
    split at h
    next he =>
      rw [he, Nat.sub_eq_zero_of_le h.le]
      rfl
    next he =>
      rw [Bool.eq_false_iff.mpr he, h, Nat.add_sub_cancel_left]
      exact normalize _

theorem correct (sub : Bool) (x y : ℕ) :
    let r := raw sub x.bits y.bits false
    (finish sub r.2 r.1.reverse).reverse = (if sub then x - y else x + y).bits := by
  simpa only [value_bits] using correct_words sub x.bits y.bits

end BinaryPT.StackVM.BitCarry
