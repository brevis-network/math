import BinaryTwo.MixedStep
import BinaryTwo.RotateDigits

/-!
# Reading estimates at unequal binary spacings

At every step the inferred chunk includes a carry correction. The
weighted corrections cancel over a full period. No carry or original
digit occurs in the definition of the decoder.
-/

namespace BinaryTwo.Mixed

open Rotation

variable {N B s e x b m : ℕ} {pos v : ℕ → ℕ}

/-- Radix of one step in the increasing list of observed bit positions. -/
def radix (pos : ℕ → ℕ) (i : ℕ) : ℕ := 2 ^ (pos (i+1) - pos i)

/-- Horner accumulation for the mixed binary chunks. -/
def scan (s e : ℕ) (pos v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => radix pos i * scan s e pos v i + chunk s e (radix pos i) (v i) (v (i+1))

private theorem next_quotient (hN : 0 < N) (b X : ℕ) :
    (b*X)/N = b*(X/N)+(b*(X%N))/N := by
  calc
    _ = (b*(N*(X/N)+X%N))/N := by rw [Nat.div_add_mod]
    _ = _ := by rw [mul_add, mul_left_comm b N, Nat.mul_add_div hN]

private theorem next_offset (hb : 0 < b) {T : ℕ} (hT : 0 < T) :
    b*(T-1)+(b-1) = b*T-1 := by
  have h := Nat.mul_le_mul_left b (show 1 ≤ T by omega)
  rw [mul_one] at h
  rw [Nat.mul_sub_left_distrib, mul_one]
  omega

theorem radix_mul (hi : ∀ i < m, pos i ≤ pos (i+1)) {i : ℕ} (h : i < m) :
    radix pos i * 2^pos i = 2^pos (i+1) := by
  rw [radix, ← pow_add, Nat.sub_add_cancel (hi i h)]

private theorem rot_next (hi : ∀ i < m, pos i ≤ pos (i+1)) {i : ℕ} (h : i < m) :
    rot N x (pos (i+1)) = (radix pos i * rot N x (pos i)) % N := by
  have ht := rot_shift N x (pos i) (pos (i+1)-pos i)
  rw [Nat.add_sub_of_le (hi i h)] at ht
  exact ht

/-- After any prefix the true register and the computed one differ by a
known offset and two endpoint carry terms. -/
theorem scan_prefix (hB : 0 < B) (hN : N+1 = s*B) (hx : x < N)
    (hstart : pos 0 = 0)
    (hpos : ∀ i < m, pos i ≤ pos (i+1))
    (hb : ∀ i < m, 2 ≤ radix pos i)
    (hs : ∀ i < m, (radix pos i + 1)*e + (radix pos i-1) < s)
    (hv : ∀ i ≤ m, Near s e (rot N x (pos i)/B) (v i))
    (i : ℕ) (hi : i ≤ m) :
    scan s e pos v i + 2^pos i * carry s (x/B) (v 0) =
      2^pos i - 1 + 2^pos i*x/N + carry s (rot N x (pos i)/B) (v i) := by
  induction i with
  | zero =>
    rw [scan,hstart,rot_zero hx,pow_zero,one_mul,one_mul,Nat.div_eq_of_lt hx]
    simp
  | succ i ih =>
    have him : i < m := hi
    have he := step hB hN (rot_lt (Nat.zero_lt_of_lt hx) x (pos i)) (hb i him)
      (hs i him) (hv i him.le) (by rw [← rot_next hpos him]; exact hv (i+1) hi)
    rw [← rot_next hpos him] at he
    let b := radix pos i
    let T := 2^pos i
    have hbt : b*T = 2^pos (i+1) := radix_mul hpos him
    have hq : 2^pos (i+1)*x/N = b*(T*x/N) + b*rot N x (pos i)/N := by
      rw [← hbt, mul_assoc, next_quotient (Nat.zero_lt_of_lt hx) b]
      rfl
    have hd := ih him.le
    have hoff : b*(T-1)+(b-1) = b*T-1 :=
      next_offset ((show 0 < 2 by decide).trans_le (hb i him)) (by unfold T; positivity)
    calc
      _ = b*(scan s e pos v i + T * carry s (x/B) (v 0)) +
          chunk s e b (v i) (v (i+1)) := by
        rw [scan, ← hbt]
        unfold b T
        ring
      _ = b*(T-1) + b*(T*x/N) +
          (chunk s e b (v i) (v (i+1)) + b*carry s (rot N x (pos i)/B) (v i)) := by
        unfold T
        rw [hd]
        ring
      _ = (b*(T-1)+(b-1)) + (b*(T*x/N)+b*rot N x (pos i)/N) +
          carry s (rot N x (pos (i+1))/B) (v (i+1)) := by
        unfold b
        rw [he]
        ring
      _ = _ := by rw [hoff,hbt,hq]

/-- Closing the cycle removes the unknown correction and the constant
offset modulo N. -/
theorem scan_correct (hB : 0 < B) (hN : N+1 = s*B) (hx : x < N)
    (hstart : pos 0 = 0) (hend : 2^pos m = N+1)
    (hpos : ∀ i < m, pos i ≤ pos (i+1))
    (hb : ∀ i < m, 2 ≤ radix pos i)
    (hs : ∀ i < m, (radix pos i + 1)*e + (radix pos i-1) < s)
    (hv : ∀ i ≤ m, Near s e (rot N x (pos i)/B) (v i))
    (hcycle : v m = v 0) : scan s e pos v m % N = x := by
  have h := scan_prefix hB hN hx hstart hpos hb hs hv m le_rfl
  have hrot : rot N x (pos m) = x := by
    rw [rot,hend,Nat.succ_mul,Nat.add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  rw [hrot,hcycle,hend,Nat.succ_mul,Nat.succ_mul,Nat.succ_sub_one,
    Nat.mul_add_div (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx,add_zero] at h
  have hh : scan s e pos v m + N*carry s (x/B) (v 0) = N+x := by omega
  calc
    _ = (scan s e pos v m + N*carry s (x/B) (v 0)) % N :=
      (Nat.add_mul_mod_self_left _ _ _).symm
    _ = x := by rw [hh,Nat.add_mod_left,Nat.mod_eq_of_lt hx]

end BinaryTwo.Mixed
