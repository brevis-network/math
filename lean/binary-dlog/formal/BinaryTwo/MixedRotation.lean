import BinaryTwo.MixedScan

/-!
# Arbitrary solutions at the even binary rotations suffice

A solve at rotation 2j gives all high and all low digit estimates.
These are observations at the positions 2j within each block of
log₂ s bits. Consecutive positions are two bits apart, except for
the one-bit step at a block boundary when the block width is odd.

The decoder below uses ⌈(log₂ s)/2⌉ pairs of multiplicity vectors.
There are no field operations in the decoder after these vectors have
been collected. Its correctness is independent of the choice of each
solution.
-/

namespace BinaryTwo.Mixed

open Rotation BinaryLog.Radix

variable {d s x : ℕ}

/-- Number of linear system solves. -/
def width (s : ℕ) : ℕ := (s.log2 + 1)/2

/-- Number of observed bit positions. -/
def slots (d s : ℕ) : ℕ := 2*d*width s

/-- Bit position of the t-th observation in cyclic order. -/
def place (s t : ℕ) : ℕ := 2*(t % width s) + s.log2*(t / width s)

theorem width_pos (p : Size d s) : 0 < width s := by
  have hs : 2 ≤ s := by have := p.hd; have := p.hs; omega
  obtain ⟨k,rfl⟩ := p.spow
  rw [width,Nat.log2_two_pow]
  by_cases hk : k=0
  · rw [hk,pow_zero] at hs
    omega
  omega

theorem trial_bound (j : Fin (width s)) : 2*j.val < s.log2 := by
  have hj := j.isLt
  change j.val < (s.log2+1)/2 at hj
  omega

theorem place_zero (s : ℕ) : place s 0 = 0 := by simp [place]

theorem place_end (p : Size d s) : place s (slots d s) = 2*s.log2*d := by
  rw [place,slots,Nat.mul_mod_left, Nat.mul_div_cancel _ (width_pos p)]
  ring

theorem place_step (p : Size d s) (t : ℕ) :
    place s (t+1) = place s t + 1 ∨ place s (t+1) = place s t + 2 := by
  have hw := width_pos p
  have hr := Nat.mod_lt t hw
  have ht := Nat.div_add_mod t (width s)
  by_cases h : t%width s + 1 < width s
  · have hd : (t+1)/width s = t/width s := by
      rw [show t+1 = width s*(t/width s)+(t%width s+1) by omega,
        Nat.mul_add_div hw, Nat.div_eq_of_lt h, add_zero]
    have hm : (t+1)%width s = t%width s+1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
    right
    rw [place,place,hd,hm]
    omega
  · have he : t+1 = width s*(t/width s + 1) := by rw [Nat.mul_succ]; omega
    have hl : 2*width s = s.log2 ∨ 2*width s = s.log2+1 := by unfold width; omega
    rw [place,place,he,Nat.mul_mod_right, Nat.mul_div_cancel_left _ hw, Nat.mul_succ]
    omega

theorem radix_bounds (p : Size d s) (t : ℕ) :
    2 ≤ radix (place s) t ∧ radix (place s) t ≤ 4 := by
  rcases place_step p t with h|h <;> rw [radix,h,Nat.add_sub_cancel_left] <;> decide

theorem precision (p : Size d s) (t : ℕ) :
    (radix (place s) t + 1)*(4*d+4) + (radix (place s) t-1) < s := by
  have h := (radix_bounds p t).2
  have he := Nat.mul_le_mul_right (4*d+4) (show radix (place s) t+1 ≤ 5 by omega)
  have := p.hs
  have := p.hd
  omega

/-- Read both halves of the same set of solutions, ordered from the
most significant block to the least significant block. -/
def view (p : Size d s) (ν μ : Fin (width s) → Fin d → ℕ) (t : ℕ) : ℕ :=
  let j : Fin (width s) := ⟨t%width s, Nat.mod_lt _ (width_pos p)⟩
  let i : Fin d := ⟨d-1-t/width s/2, lt_of_le_of_lt (Nat.sub_le _ _) (by have := p.hd; omega)⟩
  if t/width s % 2 = 0 then ν j i % s else lowView s (4*d+4) (μ j i)

/-- The cycle includes its initial observation once more at the end. -/
def observe (p : Size d s) (ν μ : Fin (width s) → Fin d → ℕ) (t : ℕ) : ℕ :=
  view p ν μ (t % slots d s)

def decode (p : Size d s) (ν μ : Fin (width s) → Fin d → ℕ) : ℕ :=
  scan s (4*d+4) (place s) (observe p ν μ) (slots d s) % ((s*s)^d-1)

variable {ν μ : Fin (width s) → Fin d → ℕ}
  (p : Size d s) (hx : x < (s*s)^d-1)
  (hobs : ∀ j : Fin (width s),
    Approximate s d (rot ((s*s)^d-1) x (2*j.val)) (ν j) (μ j))

include hx hobs

theorem view_near (t : ℕ) (ht : t < slots d s) :
    Near s (4*d+4) (rot ((s*s)^d-1) x (place s t) / ((s*s)^(d-1)*s))
      (view p ν μ t) := by
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  have hq := (Nat.div_lt_iff_lt_mul (width_pos p)).mpr (show t < 2*d*width s from ht)
  let j : Fin (width s) := ⟨t%width s, Nat.mod_lt _ (width_pos p)⟩
  let i : Fin d := ⟨d-1-t/width s/2, lt_of_le_of_lt (Nat.sub_le _ _) (by have := p.hd; omega)⟩
  have hi : d-1-i.val = t/width s/2 := by
    exact Nat.sub_sub_self (show t/width s/2 ≤ d-1 by omega)
  change Near _ _ _ (if t/width s % 2 = 0 then ν j i % s else lowView s (4*d+4) (μ j i))
  split
  · rename_i h
    have he : place s t = 2*j.val + 2*s.log2*(d-1-i.val) := by
      have hq' : t/width s = 2*(d-1-i.val) := by omega
      rw [place,hq']
      dsimp [j]
      ring
    rw [he,rotated_high p hx]
    apply near_high _ _ (hobs j i).1
    exact (Nat.div_lt_iff_lt_mul hs).mpr (Nat.mod_lt _ (Nat.mul_pos hs hs))
  · rename_i h
    have he : place s t = 2*j.val + 2*s.log2*(d-1-i.val) + s.log2 := by
      have hq' : t/width s = 2*(d-1-i.val)+1 := by omega
      rw [place,hq']
      dsimp [j]
      ring
    rw [he,rotated_low p hx]
    exact near_low (Nat.mod_lt _ hs) _ (hobs j i).2

theorem observe_near (t : ℕ) (ht : t ≤ slots d s) :
    Near s (4*d+4) (rot ((s*s)^d-1) x (place s t) / ((s*s)^(d-1)*s))
      (observe p ν μ t) := by
  rcases ht.eq_or_lt with rfl|hlt
  · rw [observe,Nat.mod_self,place_end p,rot_cycle p hx]
    have hpos : 0 < slots d s := Nat.mul_pos (Nat.mul_pos (by decide)
      (by have := p.hd; omega)) (width_pos p)
    simpa only [place_zero,rot_zero hx] using view_near p hx hobs 0 hpos
  · rw [observe,Nat.mod_eq_of_lt hlt]
    exact view_near p hx hobs t hlt

/-- Exact recovery from the even rotation solutions. -/
theorem decode_correct : decode p ν μ = x := by
  have hd : 0 < d := by have := p.hd; omega
  have hs : 0 < s := by have := p.hs; omega
  have hN : (s*s)^d-1+1 = s*((s*s)^(d-1)*s) := by
    rw [Nat.sub_add_cancel (show 0 < (s*s)^d by positivity), mul_left_comm s, ← pow_succ,
      Nat.sub_add_cancel hd]
  have hend : 2^place s (slots d s) = (s*s)^d-1+1 := by
    rw [place_end p,block_pow p,Nat.sub_add_cancel (show 0 < (s*s)^d by positivity)]
  refine scan_correct (by positivity) hN hx (place_zero s) hend
    (fun i _ => by have := place_step p i; omega) (fun i _ => (radix_bounds p i).1)
    (fun i _ => precision p i) (observe_near p hx hobs) ?_
  rw [observe,observe,Nat.mod_self,Nat.zero_mod]

end BinaryTwo.Mixed
