import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Euclidean divisions and coefficient widths

The division recurrence is the one in `Nat.xgcdAux_rec`. We count steps
until the first argument vanishes. The peak tracks both current coefficients,
the product by the quotient and every subsequent coefficient in one column
of the extended Euclidean algorithm.
-/

namespace BinaryLog.Linear.Cost

def steps (x y : ℕ) : ℕ :=
  if h : 0 < x then steps (y%x) x + 1 else 0
termination_by x
decreasing_by exact Nat.mod_lt _ (by assumption)

private theorem two_step {x r : ℕ} (hr : 0 < r) (hlt : r < x) :
    2*(x%r) < x := by
  have h₁ := Nat.mod_lt x hr
  have h₂ := Nat.le_mul_of_pos_right r (Nat.div_pos hlt.le hr)
  have h₃ := Nat.mod_add_div x r
  omega

/-- The bound only requires a bound on the first argument. In particular
the second argument may be a power produced by the merge routine. -/
theorem steps_le {x k : ℕ} (hx : x < 2^k) (y : ℕ) : steps x y ≤ 2*k := by
  induction k generalizing x y with
  | zero =>
    have h0 : x = 0 := by rw [pow_zero] at hx; omega
    rw [h0,steps,dif_neg (by decide : ¬0 < (0:ℕ))]
  | succ k ih =>
    by_cases hx' : 0 < x
    · rw [steps,dif_pos hx']
      by_cases hr : 0 < y%x
      · have hhalf := two_step hr (Nat.mod_lt y hx')
        rw [pow_succ] at hx
        have hrec := ih (by omega : x%(y%x) < 2^k) (y%x)
        rw [steps,dif_pos hr]
        omega
      · rw [steps,dif_neg hr]
        omega
    · rw [steps,dif_neg hx']
      omega

/-- Maximum absolute value in one Bézout column, including intermediate
multiplication by the integer quotient. -/
def peak (x y : ℕ) (s s' : ℤ) : ℕ :=
  if _h : 0 < x then
    let t := (y : ℤ) / x * s
    max (max s.natAbs s'.natAbs) (max t.natAbs (peak (y%x) x (s'-t) s))
  else max s.natAbs s'.natAbs
termination_by x
decreasing_by exact Nat.mod_lt _ (by assumption)

theorem peak_bound {x y k B : ℕ} {s s' : ℤ}
    (hx : x < 2^k) (hy : y < 2^k) (hs : s.natAbs ≤ B) (hs' : s'.natAbs ≤ B) :
    peak x y s s' ≤ B * (2^k)^steps x y := by
  induction x, y using Nat.gcd.induction generalizing s s' B with
  | H0 =>
    rw [peak,dif_neg (by decide : ¬0 < (0:ℕ))]
    exact (max_le hs hs').trans (Nat.le_mul_of_pos_right _ (by positivity))
  | H1 x y h ih =>
    let t := (y : ℤ) / x * s
    have ht : t.natAbs ≤ B*y := by
      rw [show t = (y : ℤ) / x * s from rfl,Int.natAbs_mul,mul_comm]
      exact Nat.mul_le_mul hs (Int.natAbs_ediv_le_natAbs _ _)
    have hn : (s'-t).natAbs ≤ B*2^k := by
      calc
        _ ≤ s'.natAbs + t.natAbs := Int.natAbs_sub_le _ _
        _ ≤ B + B*y := Nat.add_le_add hs' ht
        _ = B*(y+1) := by ring
        _ ≤ B*2^k := Nat.mul_le_mul_left _ hy
    have hm : B ≤ B*2^k := Nat.le_mul_of_pos_right _ (by positivity)
    have hrec := ih ((Nat.mod_lt y h).trans hx) hx hn (hs.trans hm)
    have hmul : B*2^k ≤ B*2^k*(2^k)^steps (y%x) x :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [peak,dif_pos h,steps,dif_pos h,pow_succ',← Nat.mul_assoc]
    exact max_le ((max_le hs hs').trans (hm.trans hmul))
      (max_le (ht.trans ((Nat.mul_le_mul_left _ hy.le).trans hmul)) hrec)

/-- The two tracked columns include the actual output of mathlib's
extended gcd routine. -/
theorem xgcd_le_peak (x y : ℕ) (s t s' t' : ℤ) :
    ((Nat.xgcdAux x s t y s' t').2.1).natAbs ≤ peak x y s s' ∧
    ((Nat.xgcdAux x s t y s' t').2.2).natAbs ≤ peak x y t t' := by
  induction x, y using Nat.gcd.induction generalizing s t s' t' with
  | H0 =>
    rw [Nat.xgcd_zero_left,peak,peak,dif_neg (by decide : ¬0 < (0:ℕ)),
      dif_neg (by decide : ¬0 < (0:ℕ))]
    exact ⟨le_max_right _ _,le_max_right _ _⟩
  | H1 x y h ih =>
    rw [Nat.xgcdAux_rec h,peak.eq_1 x y s s',peak.eq_1 x y t t',dif_pos h,dif_pos h]
    obtain ⟨h₁,h₂⟩ := ih (s' - (y:ℤ)/x*s) (t' - (y:ℤ)/x*t) s t
    exact ⟨h₁.trans ((le_max_right _ _).trans (le_max_right _ _)),
      h₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- A conservative quadratic bound on bit length applies to all signed
coefficient intermediates when the gcd arguments have at most `k` bits. -/
theorem peak_bits {x y k : ℕ} (hx : x < 2^k) (hy : y < 2^k)
    {s s' : ℤ} (hs : s.natAbs ≤ 1) (hs' : s'.natAbs ≤ 1) :
    peak x y s s' ≤ 2^(2*k^2) := by
  have hh := peak_bound hx hy hs hs'
  rw [one_mul,← pow_mul] at hh
  refine hh.trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.mul_le_mul_left _ (steps_le hx y)).trans (by exact le_of_eq (by ring))

theorem bezout_bits {x y k : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    (x.gcdA y).natAbs ≤ 2^(2*k^2) ∧ (x.gcdB y).natAbs ≤ 2^(2*k^2) := by
  have hh := xgcd_le_peak x y 1 0 0 1
  rw [Nat.xgcdAux_val,Nat.xgcd_val] at hh
  exact ⟨hh.1.trans (peak_bits hx hy (by decide) (by decide)),
    hh.2.trans (peak_bits hx hy (by decide) (by decide))⟩

end BinaryLog.Linear.Cost
