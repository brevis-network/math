import BinaryTwo.Basic
import Mathlib.Data.Nat.Log

/-!
# Circular binary shifts and the two radix-s half-digits

Multiplication by a binary power rotates the represented word modulo
one less than a power of two. We prove the coordinate identities by
splitting at the desired weight and exchanging the two pieces.
-/

namespace BinaryTwo.Rotation

open BinaryLog.Radix

variable {s d N B x u w : ℕ}

def rot (N x h : ℕ) : ℕ := (2^h*x) % N

theorem rot_zero (hx : x < N) : rot N x 0 = x := by
  rw [rot, pow_zero, one_mul, Nat.mod_eq_of_lt hx]

theorem rot_lt (hN : 0 < N) (x i : ℕ) : rot N x i < N :=
  Nat.mod_lt _ hN

theorem rot_shift (N x h g : ℕ) : rot N x (h+g) = (2^g * rot N x h) % N := by
  rw [rot, rot, Nat.mul_mod_mod, Nat.add_comm h g, pow_add, Nat.mul_assoc]

theorem block_pow (p : Size d s) (j : ℕ) :
    2^(2*s.log2*j) = (s*s)^j := by
  obtain ⟨k, hk⟩ := p.spow
  rw [hk, Nat.log2_two_pow, pow_mul, two_mul, pow_add]

theorem rot_cycle (p : Size d s) (hx : x < (s*s)^d-1) :
    rot ((s*s)^d-1) x (2*s.log2*d) = x := by
  rw [rot, block_pow p]
  let m := (s*s)^d
  have hm : 0 < m := by unfold m; omega
  change (m*x) % (m-1) = x
  rw [show m*x = x+(m-1)*x by rw [Nat.add_comm x, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- Extract any digit of width s by rotating it to the top place.
The strict bound on x excludes the all-maximal digit string. -/
theorem top_shift (hu : 0 < u) (hw : 0 < w) (hs : 0 < s)
    (hN : N = u*s*w-1) (hB : B = u*w) (hx : x < N) :
    ((w*x)%N)/B = x/u%s := by
  subst N B
  let L := u*s
  let a := x/L
  let b := x%L
  have hL : 0 < L := Nat.mul_pos hu hs
  have he : b + L*a = x := Nat.mod_add_div _ _
  have ha : a < w := (Nat.div_lt_iff_lt_mul hL).mpr (by
    rw [Nat.mul_comm w]; unfold L; omega)
  have hb : b < L := Nat.mod_lt _ hL
  have hx' : x < L*w-1 := hx
  have hcases : b+1 < L ∨ a+1 < w := by
    by_contra! hn
    have hw' : w = a+1 := by omega
    rw [hw', Nat.mul_succ] at hx'
    omega
  have hshort : a + w*b < L*w-1 := by
    rcases hcases with h | h
    · have hm := Nat.mul_lt_mul_of_pos_left h hw
      rw [Nat.mul_succ, Nat.mul_comm w L] at hm
      omega
    · have hm := Nat.mul_le_mul_left w hb
      rw [Nat.mul_succ, Nat.mul_comm w L] at hm
      omega
  have hprod : w*x = (a+w*b) + (L*w-1)*a := by
    have h1 : L*w-1+1 = L*w := Nat.sub_add_cancel (Nat.mul_pos hL hw)
    calc
      _ = w*(b + L*a) := by rw [he]
      _ = w*b + L*w*a := by ring
      _ = _ := by
        nth_rw 1 [← h1]
        ring
  change ((w*x)%(L*w-1))/(u*w) = _
  rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hshort,
    Nat.mul_comm u w, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hw,
    Nat.div_eq_of_lt ha, Nat.zero_add]
  exact Nat.mod_mul_right_div_self x u s

/-- Both halves share the same rotation identity, differing by a
single extra block of log₂ s binary places. -/
theorem rotated_high (p : Size d s) (hx : x < (s*s)^d-1) (j : ℕ) (i : Fin d) :
    rot ((s*s)^d-1) x (j + 2*s.log2*(d-1-i.val)) / ((s*s)^(d-1)*s) =
      high s d (rot ((s*s)^d-1) x j) i := by
  have hs : 0 < s := by have := p.hs; have := p.hd; omega
  let q := s*s
  let w := q^(d-1-i.val)
  let u := q^i.val*s
  have hw : 0 < w := by unfold w q; positivity
  have hu : 0 < u := by unfold u q; positivity
  have hp : q^i.val*w = q^(d-1) := by
    unfold w
    rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ d-1)]
  have hB : q^(d-1)*s = u*w := by unfold u; rw [← hp]; ring
  have hm : q^d-1 = u*s*w-1 := by
    rw [mul_right_comm u s w, ← hB, mul_assoc, ← pow_succ q (d-1),
      Nat.sub_add_cancel (by have := p.hd; omega)]
  rw [rot_shift, block_pow p, top_shift hu hw hs hm hB (rot_lt (Nat.zero_lt_of_lt hx) _ _)]
  unfold high unpack u q
  rw [Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

theorem rotated_low (p : Size d s) (hx : x < (s*s)^d-1) (j : ℕ) (i : Fin d) :
    rot ((s*s)^d-1) x (j + 2*s.log2*(d-1-i.val) + s.log2) / ((s*s)^(d-1)*s) =
      low s d (rot ((s*s)^d-1) x j) i := by
  have hs : 0 < s := by have := p.hs; have := p.hd; omega
  let q := s*s
  let w := q^(d-1-i.val)*s
  let u := q^i.val
  have hw : 0 < w := by unfold w q; positivity
  have hu : 0 < u := by unfold u q; positivity
  have hB : q^(d-1)*s = u*w := by
    unfold u w
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ d-1)]
  have hm : q^d-1 = u*s*w-1 := by
    rw [mul_right_comm u s w, ← hB, mul_assoc, ← pow_succ q (d-1),
      Nat.sub_add_cancel (by have := p.hd; omega)]
  have hsp : 2^s.log2 = s := by
    obtain ⟨k, hk⟩ := p.spow
    rw [hk, Nat.log2_two_pow]
  rw [Nat.add_assoc j, rot_shift, pow_add, block_pow p, hsp,
    top_shift hu hw hs hm hB (rot_lt (Nat.zero_lt_of_lt hx) _ _)]
  unfold low unpack
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right s s)]

end BinaryTwo.Rotation
