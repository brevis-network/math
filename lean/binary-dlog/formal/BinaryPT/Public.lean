import BinaryPT.Types
import BinaryHermite.Period

/-!
# Public bit strings and answers

These codes are fixed independently of the choice of intermediate
algorithms. In particular, no auxiliary field or advice is supplied
to the program. The input width is linear in the field degree on
correctly sized coefficient lists.
-/

namespace BinaryPT

open BinaryHermite (Report)

abbrev Bits := List (ZMod 2)

instance : Pack Report where
  encode r := encode (r.period, r.answer)

@[simp] theorem encode_report (r : Report) :
    encode r = Tree.pair (.num r.period) (encode r.answer) := rfl

instance : FaithfulPack Report where
  inj := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    cases b <;> cases d <;> simp_all

structure Request where
  n : ℕ
  cs : Bits
  xs : Bits
  ys : Bits

def input (n : ℕ) (cs xs ys : Bits) : Tree := encode (n,cs,xs,ys)

def output (r : Option Report) : Tree := encode r

instance : Pack Request where
  encode i := input i.n i.cs i.xs i.ys

def Request.word (i : Request) := input i.n i.cs i.xs i.ys

@[simp] theorem output_none : output none = .num 0 := rfl

@[simp] theorem output_negative (p : ℕ) :
    output (some ⟨p,none⟩) = .pair (.pair (.num p) (.num 0)) (.num 0) := rfl

@[simp] theorem output_positive (p j : ℕ) :
    output (some ⟨p,some j⟩) = .pair (.pair (.num p) (.pair (.num j) (.num 0))) (.num 0) := rfl

theorem output_injective : Function.Injective output := by
  rintro (_|r) (_|s) h
  · rfl
  · simp [output] at h
  · simp [output] at h
  · apply congrArg some
    apply FaithfulPack.inj
    exact (Tree.pair.inj h).1

theorem bit_width (b : ZMod 2) : (encode b).width ≤ 2 := by
  have hb : b.val < 2 := ZMod.val_lt _
  rw [encode_zmod,Tree.width]
  rcases (show b.val=0 ∨ b.val=1 by omega) with h|h <;> rw [h] <;> decide

theorem bits_width (v : Bits) :
    v.length + 1 ≤ (encode v).width ∧ (encode v).width ≤ 3*v.length + 1 := by
  induction v with
  | nil => decide
  | cons b v ih =>
    have hb := bit_width b
    rw [List.length_cons,encode_cons,Tree.width]
    omega

theorem input_width (n : ℕ) (cs xs ys : Bits) :
    let m := cs.length + xs.length + ys.length
    n.size + m ≤ (input n cs xs ys).width ∧
    (input n cs xs ys).width ≤ n.size + 3*m + 7 := by
  have h₁ := bits_width cs
  have h₂ := bits_width xs
  have h₃ := bits_width ys
  simp only [input,encode_prod,encode_nat,Tree.width]
  omega

theorem input_width_valid {n : ℕ} {cs xs ys : Bits}
    (hc : cs.length=n+1) (hx : xs.length=n) (hy : ys.length=n) :
    n ≤ (input n cs xs ys).width ∧ (input n cs xs ys).width ≤ 10*(n+1) := by
  have := input_width n cs xs ys
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

end BinaryPT
