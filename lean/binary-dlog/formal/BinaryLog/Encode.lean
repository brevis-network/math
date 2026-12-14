import BinaryLog.Radix
import BinaryLog.Size
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fixed-length binary representation of the advice table

The index order can be any fixed enumeration of the table's input field.
Each word uses exactly `n` bits in little-endian order. The all-ones
word is a valid bit string but not a canonical residue modulo `2^n-1`.
-/

namespace BinaryLog.Encode

open BinaryLog.Radix

variable {n s k d : ℕ} {I : Type*}

/-- Low `n` bits of an integer, least significant bit first. -/
def bits (n x : ℕ) (j : Fin n) : Bool := decide (unpack 2 n x j = 1)

/-- The integer represented by a single word. -/
def value (w : Fin n → Bool) : ℕ := pack 2 (fun j => (w j).toNat)

private theorem bool_digit (w : Fin n → Bool) (j : Fin n) : (w j).toNat < 2 := by
  cases w j <;> decide

theorem value_lt (w : Fin n → Bool) : value w < 2^n :=
  pack_lt (by decide) _ (bool_digit w)

theorem value_bits (x : ℕ) (hx : x < 2^n) : value (bits n x) = x := by
  have he : (fun j => (bits n x j).toNat) = unpack 2 n x := by
    funext j
    have h := unpack_lt (x := x) (by decide : 0 < 2) j
    rcases show unpack 2 n x j = 0 ∨ unpack 2 n x j = 1 by omega with hh|hh <;>
      simp [bits, hh]
  rw [value, he, pack_unpacked hx]

theorem bits_value (w : Fin n → Bool) : bits n (value w) = w := by
  funext j
  rw [bits, value, unpack_pack (by decide : 0 < 2) _ (bool_digit w)]
  change decide ((w j).toNat = 1) = w j
  cases w j <;> decide

/-- Concatenate words in the given order. -/
def encode (e : I ≃ Fin s) (n : ℕ) (logs : I → ℕ) (p : Fin (s*n)) : Bool :=
  let ij : Fin s × Fin n := finProdFinEquiv.symm p
  bits n (logs (e.symm ij.1)) ij.2

/-- Recover a table entry directly from the corresponding block. -/
def decode (e : I ≃ Fin s) (n : ℕ) (code : Fin (s*n) → Bool) (i : I) : ℕ :=
  value (fun j => code (finProdFinEquiv (e i, j)))

theorem decode_lt (e : I ≃ Fin s) (n : ℕ) (code : Fin (s*n) → Bool) (i : I) :
    decode e n code i < 2^n := value_lt _

theorem decode_encode (e : I ≃ Fin s) (n : ℕ) (logs : I → ℕ)
    (h : ∀ i, logs i < 2^n) : decode e n (encode e n logs) = logs := by
  funext i
  simpa only [decode, encode, Equiv.symm_apply_apply] using value_bits (logs i) (h i)

theorem decode_encode_logs (e : I ≃ Fin s) (n : ℕ) (logs : I → ℕ)
    (h : ∀ i, logs i < 2^n-1) : decode e n (encode e n logs) = logs :=
  decode_encode e n logs fun i => (h i).trans_le (Nat.sub_le _ _)

theorem encode_decode (e : I ≃ Fin s) (n : ℕ) (code : Fin (s*n) → Bool) :
    encode e n (decode e n code) = code := by
  funext p
  obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := s) (n := n)).surjective p
  simp only [encode, decode, Equiv.symm_apply_apply, Equiv.apply_symm_apply, bits_value]

/-- A canonical norm-log table has a unique binary encoding of the
polynomial length given in `Size.Bounds`. This is a size result for the
table, independent of how it is constructed. -/
theorem advice (size : Size.Bounds n k d) (e : I ≃ Fin ((2^k)^2))
    (logs : I → ℕ) (h : ∀ i, logs i < 2^n-1) :
    (2^k)^2 * n ≤ 4194304 * n^5 ∧
      ∃! code : Fin ((2^k)^2 * n) → Bool, decode e n code = logs := by
  refine ⟨size.hbits, encode e n logs, decode_encode_logs e n logs h, ?_⟩
  intro code hc
  rw [← hc, encode_decode]

end BinaryLog.Encode
