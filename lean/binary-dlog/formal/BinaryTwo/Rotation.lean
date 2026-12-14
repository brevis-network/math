import BinaryTwo.RotateDigits
import BinaryLog.Radix

/-!
# Integer recovery from the rotating high-digit observations

A circularly shifted exponent is observed with a one-sided error.
Rounding the difference of two successive observations yields a small
integer. Its binary weighted sum recovers the exponent modulo the group
order because the unknown wrap corrections telescope.
-/

namespace BinaryTwo.Rotation

open BinaryLog.Radix

variable {d s N B x y j : ℕ}

/-- The possible wrap when an estimate of a digit is reduced modulo s. -/
def wraps (s a ν : ℕ) : ℕ := (a+(ν+s-a)%s)/s

/-- A single nonnegative rounded difference. -/
def rounded (s ν μ : ℕ) : ℕ := (2*(ν%s) + 2*s + s/2 - μ%s)/s

/-- Accumulate the rounded differences from most to least significant. -/
def accumulate (s : ℕ) (ν : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*accumulate s ν j + rounded s (ν j) (ν (j+1))

theorem wraps_le {a ν : ℕ} (ha : a < s) : wraps s a ν ≤ 1 := by
  have hs : 0 < s := Nat.zero_lt_of_lt ha
  have he := Nat.mod_lt (ν+s-a) hs
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (by omega))

theorem wraps_spec {a : ℕ} (ha : a < s) (ν : ℕ) :
    ν%s + s*wraps s a ν = a + (ν+s-a)%s := by
  have h := Nat.mod_add_div (a+(ν+s-a)%s) s
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : a ≤ ν+s), Nat.add_mod_right] at h
  exact h

/-- A binary rotation changes the highest block exactly as ordinary
doubling with one incoming and one outgoing bit. -/
theorem double_block (hB : 0 < B) (hN : N+1 = B*s) {b : ℕ}
    (hb : b ≤ 1) (hxy : 2*x = y + N*b) :
    ∃ f : ℕ, f ≤ 1 ∧ 2*(x/B) + f = y/B + s*b := by
  obtain ⟨f, hf, h⟩ := quotient_carry x x B b hB hb
  have he : x+x+b = y + B*(s*b) := by
    rw [← Nat.mul_assoc, ← hN, Nat.add_mul, Nat.one_mul]
    omega
  rw [he, Nat.add_mul_div_left _ _ hB, ← two_mul] at h
  exact ⟨f, hf, h.symm⟩

/-- The rounding error is bounded strictly within one unit of the
quotient. The two wrap terms need no case distinction. -/
theorem rounded_eq (p : Size d s) {a a' b f ν μ : ℕ}
    (ha : a < s) (ha' : a' < s) (hf : f ≤ 1) (hd : 2*a + f = a' + s*b)
    (hν : (ν+s-a)%s ≤ 4*d+4) (hμ : (μ+s-a')%s ≤ 4*d+4) :
    rounded s ν μ + 2*wraps s a ν = 2+b+wraps s a' μ := by
  have := p.hs
  have := p.hd
  have hs := Nat.zero_lt_of_lt ha
  have hv := wraps_spec ha ν
  have hm := wraps_spec ha' μ
  have hm' := Nat.mod_lt μ hs
  let z := s/2 + 2*((ν+s-a)%s) - (μ+s-a')%s - f
  have hz : z < s := by unfold z; omega
  have hs' : 2*(ν%s)+2*s+s/2-μ%s + s*(2*wraps s a ν) = z + s*(2+b+wraps s a' μ) := by
    rw [show s*(2*wraps s a ν) = 2*(s*wraps s a ν) by ring,
      show s*(2+b+wraps s a' μ) = 2*s + s*b + s*wraps s a' μ by ring]
    unfold z
    omega
  have hu := congrArg (fun y => y/s) hs'
  rw [Nat.add_mul_div_left _ _ hs, Nat.add_mul_div_left _ _ hs,
    Nat.div_eq_of_lt hz, Nat.zero_add] at hu
  exact hu

/-- The analytical lift of a circular observation. Only the proof
uses this quantity. -/
def state (N B s x ν : ℕ) : ℕ := x + N*(2-wraps s (x/B) ν)

theorem rot_double (hN : 0 < N) (x j : ℕ) :
    ∃ b : ℕ, b ≤ 1 ∧ 2*rot N x j = rot N x (j+1) + N*b := by
  have ht := rot_lt hN x j
  have hb : 2*rot N x j / N < 2 := (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
  refine ⟨2*rot N x j / N, by omega, ?_⟩
  rw [rot_shift, pow_one, Nat.mod_add_div]

theorem state_step (p : Size d s) (hB : 0 < B) (hN : N+1 = B*s)
    (hx : x < N) (hy : y < N) {b ν μ : ℕ} (hb : b ≤ 1) (hxy : 2*x = y + N*b)
    (hν : (ν+s-x/B)%s ≤ 4*d+4) (hμ : (μ+s-y/B)%s ≤ 4*d+4) :
    2*state N B s x ν = state N B s y μ + N*rounded s ν μ := by
  have ha : x/B < s := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; omega)
  have ha' : y/B < s := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨f, hf, h⟩ := double_block hB hN hb hxy
  have hr := rounded_eq p ha ha' hf h hν hμ
  have hr' := congrArg (fun z => N*z) hr
  change N*(rounded s ν μ + 2*wraps s (x/B) ν) =
    N*(2+b+wraps s (y/B) μ) at hr'
  rw [Nat.mul_add, mul_left_comm N 2, Nat.mul_add N (2+b), Nat.mul_add N 2] at hr'
  have haux (c : ℕ) (hc : c ≤ 1) : N*(2-c) + N*c = N*2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : c ≤ 2)]
  have hu := haux _ (wraps_le (ν:=ν) ha)
  have hv := haux _ (wraps_le (ν:=μ) ha')
  unfold state
  omega

theorem telescope (N s : ℕ) (ν Z : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ j < m, 2*Z j = Z (j+1) + N*rounded s (ν j) (ν (j+1))) :
    2^m * Z 0 = Z m + N*accumulate s ν m := by
  induction m with
  | zero => simp [accumulate]
  | succ m ih =>
    rw [pow_succ', Nat.mul_assoc, ih (fun j hj => hstep j (by omega)), Nat.mul_add,
      hstep m (by omega), accumulate]
    ring

/-- Exact reconstruction for any periodic sequence supplying the
required high-block error estimates. -/
theorem recover_word (p : Size d s) (hB : 0 < B) (hN : N+1 = B*s)
    (hx : x < N) {m : ℕ} (hm : 2^m = N+1)
    (ν : ℕ → ℕ) (hcycle : ν m = ν 0)
    (hobs : ∀ j ≤ m, (ν j+s-rot N x j / B)%s ≤ 4*d+4) :
    accumulate s ν m % N = x := by
  let Z := fun j => state N B s (rot N x j) (ν j)
  have hp := Nat.zero_lt_of_lt hx
  have hh : rot N x m = x := by
    rw [rot, hm, Nat.succ_mul, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have he : Z m = Z 0 := by unfold Z; rw [hh, hcycle, rot_zero hx]
  have hstep (j : ℕ) (hj : j < m) :
      2*Z j = Z (j+1) + N*rounded s (ν j) (ν (j+1)) := by
    obtain ⟨b, hb, hb'⟩ := rot_double hp x j
    exact state_step p hB hN (rot_lt hp _ _) (rot_lt hp _ _) hb hb'
      (hobs j hj.le) (hobs _ hj)
  have ht := telescope N s ν Z m hstep
  rw [hm, Nat.succ_mul, he, Nat.add_comm (N*Z 0)] at ht
  have hd : Z 0 = accumulate s ν m := Nat.mul_left_cancel hp (Nat.add_left_cancel ht)
  rw [← hd]
  unfold Z state
  rw [rot_zero hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- Index into the original list of radix-s² positions after a binary
rotation. -/
def place (p : Size d s) (j : ℕ) : Fin d :=
  ⟨d-1-j/(2*s.log2), (Nat.sub_le _ _).trans_lt (by have := p.hd; omega)⟩

/-- The observations for the complete circular word, using only
2 log₂ s tables and d multiplicities from each. -/
def observe (p : Size d s) (ν : ℕ → Fin d → ℕ) (j : ℕ) : ℕ :=
  let i := j % (2*s.log2*d)
  ν (i % (2*s.log2)) (place p i)

def decode (p : Size d s) (ν : ℕ → Fin d → ℕ) : ℕ :=
  accumulate s (observe p ν) (2*s.log2*d) % ((s*s)^d-1)

def HighObservations (s d x : ℕ) (ν : ℕ → Fin d → ℕ) : Prop :=
  ∀ j < 2*s.log2, ∀ i,
    (ν j i+s-high s d (rot ((s*s)^d-1) x j) i)%s ≤ 4*d+4

theorem width_pos (p : Size d s) : 0 < 2*s.log2 := by
  have := p.hd
  have := p.hs
  obtain ⟨k, hk⟩ := p.spow
  have hn : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hk
    omega
  rw [hk, Nat.log2_two_pow]
  omega

theorem observe_cycle (p : Size d s) (ν : ℕ → Fin d → ℕ) :
    observe p ν (2*s.log2*d) = observe p ν 0 := by
  simp only [observe, Nat.mod_self, Nat.zero_mod]

theorem observe_lt (p : Size d s) (hx : x < (s*s)^d-1) {ν : ℕ → Fin d → ℕ}
    (hν : HighObservations s d x ν) (hj : j < 2*s.log2*d) :
    (observe p ν j+s-rot ((s*s)^d-1) x j / ((s*s)^(d-1)*s))%s ≤ 4*d+4 := by
  have hw := width_pos p
  have hi : j/(2*s.log2) < d :=
    (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm d])
  have hh : d-1-(place p j).val = j/(2*s.log2) := by
    exact Nat.sub_sub_self (Nat.le_sub_one_of_lt hi)
  have hf := rotated_high p hx (j%(2*s.log2)) (place p j)
  rw [hh, Nat.mod_add_div] at hf
  unfold observe
  rw [Nat.mod_eq_of_lt hj, hf]
  exact hν _ (Nat.mod_lt _ hw) _

/-- Only the upper multiplicities are needed for this decoder. -/
theorem decode_eq (p : Size d s) (hx : x < (s*s)^d-1) (ν : ℕ → Fin d → ℕ)
    (hν : HighObservations s d x ν) : decode p ν = x := by
  have hs : 0 < s := by have := p.hs; have := p.hd; omega
  have hd : 0 < d := by have := p.hd; omega
  have hN : (s*s)^d-1+1 = (s*s)^(d-1)*s*s := by
    rw [Nat.sub_add_cancel (by omega), Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  have hm : 2^(2*s.log2*d) = (s*s)^d-1+1 := by rw [block_pow p, Nat.sub_add_cancel (by omega)]
  apply recover_word p (by positivity) hN hx hm _ (observe_cycle p ν)
  intro j hj
  rcases lt_or_eq_of_le hj with ht | rfl
  · exact observe_lt p hx hν ht
  · rw [observe_cycle, rot_cycle p hx, ← rot_zero hx]
    exact observe_lt p hx hν (Nat.mul_pos (width_pos p) hd)

theorem unique (p : Size d s) (hx : x < (s*s)^d-1) (hy : y < (s*s)^d-1)
    (ν : ℕ → Fin d → ℕ) (hν : HighObservations s d x ν) (hμ : HighObservations s d y ν) :
    x = y := (decode_eq p hx ν hν).symm.trans (decode_eq p hy ν hμ)

end BinaryTwo.Rotation
