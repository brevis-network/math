import BinaryHermite.Basic
import BinaryHermite.MinimumBasic
import BinaryLog.Radix

/-!
# From scaled powers to Hermite tables

The Frobenius orbit gives the linear factors of the digit polynomial.
A probe at one index cyclically adds to the corresponding radix digit.
All assertions concern the specified table inputs only, and the unknown
scalar is preserved by every probe.
-/

namespace BinaryHermite.Power

open Polynomial BinaryLog.Radix

variable {K : Type*} [Field K] {q d r Q h x : ℕ} {β u z : K} {μ : Finset K}

/-- Coefficients of the conjugate linear factors. -/
def orbit (q d : ℕ) (β : K) : Fin d → K := fun i => β^(q^i.val)

def table (β u : K) (x : ℕ) (z : K) : K := u*(1+β*z)^x

def next (i : Fin d) : Fin d := ⟨(i.val+1)%d,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def shiftExponent (q r : ℕ) (i : Fin d) (x v : ℕ) :=
  (x + r*v*q^i.val) % (q^d-1)

theorem q_pow (p : Size d r Q h) : ∃ k : ℕ, r*Q=2^k := by
  obtain ⟨a,ha⟩ := p.rpow
  obtain ⟨b,hb⟩ := p.Qpow
  exact ⟨a+b,by rw [ha,hb,pow_add]⟩

theorem q_large (p : Size d r Q h) : 1 < r*Q := by
  have := p.hd
  have := p.hr
  have := p.hQ
  exact lt_of_lt_of_le (show 1 < r by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem period_pos (p : Size d r Q h) : 0 < (r*Q)^d-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := p.hd; omega) (q_large p))

theorem shift_lt (p : Size d r Q h) (i : Fin d) (x v : ℕ) :
    shiftExponent (r*Q) r i x v < (r*Q)^d-1 := Nat.mod_lt _ (period_pos p)

theorem not_fixed (p : Size d r Q h) (hinj : Function.Injective (orbit (r*Q) d β)) :
    β^(r*Q) ≠ β := by
  intro he
  have := p.hd
  have hh : (⟨1,by omega⟩ : Fin d) = ⟨0,by omega⟩ := hinj (by simpa [orbit] using he)
  exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val hh)

theorem orbit_nz (p : Size d r Q h) (hinj : Function.Injective (orbit (r*Q) d β))
    (i : Fin d) : orbit (r*Q) d β i ≠ 0 := by
  apply pow_ne_zero
  intro he
  apply not_fixed p hinj
  rw [he,zero_pow (by have := q_large p; omega : r*Q ≠ 0)]

theorem orbit_next (hβ : β^(q^d) = β) (i : Fin d) :
    (orbit q d β i)^q = orbit q d β (next i) := by
  change (β^(q^i.val))^q = β^(q^((i.val+1)%d))
  rw [← pow_mul,← pow_succ]
  rcases (show i.val+1≤d by omega).eq_or_lt with hi|hi
  · rw [hi,Nat.mod_self,pow_zero,pow_one,hβ]
  · rw [Nat.mod_eq_of_lt hi]

theorem fixed_iterate (hz : z^q=z) (j : ℕ) : z^(q^j)=z := by
  induction j with
  | zero => rw [pow_zero,pow_one]
  | succ j ih => rw [pow_succ,pow_mul,ih,hz]

variable [CharP K 2]

theorem frobenius_injective (hq : ∃ k : ℕ, q=2^k) :
    Function.Injective (fun x : K => x^q) := by
  obtain ⟨k,rfl⟩ := hq
  intro a b he
  apply sub_eq_zero.mp
  exact eq_zero_of_pow_eq_zero (by rw [sub_pow_char_pow]; exact sub_eq_zero.mpr he :
    (a-b)^(2^k)=0)

/-- The usual degree condition implies distinctness of the orbit. -/
theorem injective_of_degree (p : Size d r Q h)
    (hβ : ∀ j, 0 < j → j < d → β^((r*Q)^j) ≠ β) :
    Function.Injective (orbit (r*Q) d β) := by
  have aux (i j : Fin d) (hlt : i.val<j.val)
      (he : orbit (r*Q) d β j = orbit (r*Q) d β i) : False := by
    apply hβ (j.val-i.val) (by omega) (by omega)
    obtain ⟨k,hk⟩ := q_pow p
    apply frobenius_injective (K:=K) (q:=(r*Q)^i.val)
      ⟨k*i.val,by rw [hk,pow_mul]⟩
    change (β^((r*Q)^(j.val-i.val)))^((r*Q)^i.val) = _
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel hlt.le]
    exact he
  intro i j he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (aux i j h he.symm).elim
  · exact h
  · exact (aux j i h he).elim

theorem orbit_power_injective (p : Size d r Q h)
    (hinj : Function.Injective (orbit (r*Q) d β)) :
    Function.Injective (fun i => (orbit (r*Q) d β i)^r) :=
  (frobenius_injective p.rpow).comp hinj

theorem conjugate_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ) (β : K)
    (i : ℕ) (hz : z ∈ μ) :
    (1+β*z)^((r*Q)^i) = 1+β^((r*Q)^i)*z := by
  obtain ⟨k,hk⟩ := q_pow p
  have he : (r*Q)^i = 2^(k*i) := by rw [hk,pow_mul]
  rw [he,add_pow_char_pow,one_pow,mul_pow,← he,fixed_iterate (H.fixed _ hz)]

theorem factor_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ) (β : K)
    (i : Fin d) (hz : z ∈ μ) :
    (factor (orbit (r*Q) d β i)).eval z = (1+β*z)^((r*Q)^i.val) := by
  rw [conjugate_eval p H β _ hz,factor,eval_add,eval_one,eval_mul,eval_C,eval_X]
  rfl

theorem base_nz (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hinj : Function.Injective (orbit (r*Q) d β)) (hz : z ∈ μ) :
    1+β*z ≠ 0 := by
  intro he
  have hq := conjugate_eval p H β 1 hz
  rw [pow_one,he,zero_pow (by have := q_large p; omega : r*Q ≠ 0)] at hq
  exact not_fixed p hinj (mul_right_cancel₀ (H.nz z hz) (add_left_cancel (hq.symm.trans he.symm)))

theorem eval_nz (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hinj : Function.Injective (orbit (r*Q) d β)) (i : Fin d) (hz : z ∈ μ) :
    (factor (orbit (r*Q) d β i)).eval z ≠ 0 := by
  rw [factor_eval p H β i hz]
  exact pow_ne_zero _ (base_nz p H hinj hz)

theorem next_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (i : Fin d) (hz : z ∈ μ) :
    (factor (orbit (r*Q) d β i)).eval z ^ (r*Q) =
      (factor (orbit (r*Q) d β (next i))).eval z := by
  have h := conjugate_eval p H (orbit (r*Q) d β i) 1 hz
  rw [pow_one,orbit_next hβ] at h
  simpa only [factor,eval_add,eval_one,eval_mul,eval_C,eval_X] using h

theorem period (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (hinj : Function.Injective (orbit (r*Q) d β))
    (hz : z ∈ μ) : (1+β*z)^((r*Q)^d-1) = 1 := by
  apply mul_right_cancel₀ (base_nz p H hinj hz)
  have he : 1 ≤ (r*Q)^d := by have := period_pos p; omega
  rw [one_mul,← pow_succ,Nat.sub_add_cancel he,conjugate_eval p H β _ hz,hβ]

/-- Multiplying the conjugate factors is exactly radix evaluation. -/
theorem packed_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ) (β u : K)
    (y : Fin d → ℕ) (hz : z ∈ μ) :
    (actual (orbit (r*Q) d β) y u).eval z = table β u (pack (r*Q) y) z := by
  rw [actual,eval_mul,eval_C,powers,eval_prod,table,pack,← Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [eval_pow,factor_eval p H β i hz,pow_mul]

theorem actual_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ) (β u : K)
    (hx : x < (r*Q)^d-1) (hz : z ∈ μ) :
    (actual (orbit (r*Q) d β) (unpack (r*Q) d x) u).eval z = table β u x z := by
  rw [packed_eval p H β u _ hz,pack_unpacked (by omega : x < (r*Q)^d)]

theorem shift_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (hinj : Function.Injective (orbit (r*Q) d β))
    (u : K) (i : Fin d) (x v : ℕ) (hz : z ∈ μ) :
    shift r (orbit (r*Q) d β) (table β u x) i v z =
      table β u (shiftExponent (r*Q) r i x v) z := by
  rw [shift_apply,factor_eval p H β i hz,shiftExponent,table,table,
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (period p H hβ hinj hz),
    pow_add,mul_assoc,pow_mul' _ (r*v) ((r*Q)^i.val)]

/-- A simultaneous shift uses the same period and preserves the scale. -/
theorem add_eval (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (hinj : Function.Injective (orbit (r*Q) d β))
    (u : K) (x t : ℕ) (hz : z ∈ μ) :
    table β u x z * (1+β*z)^t = table β u ((x+t)%((r*Q)^d-1)) z := by
  rw [table,table,pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (period p H hβ hinj hz),
    pow_add,mul_assoc]

theorem shift_actual (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (hinj : Function.Injective (orbit (r*Q) d β))
    (u : K) (i : Fin d) (x v : ℕ) (hz : z ∈ μ) :
    (actual (orbit (r*Q) d β) (unpack (r*Q) d (shiftExponent (r*Q) r i x v)) u).eval z =
      shift r (orbit (r*Q) d β) (table β u x) i v z := by
  rw [actual_eval p H β u (shift_lt p i x v) hz,shift_eval p H hβ hinj u i x v hz]

theorem add_actual (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (hinj : Function.Injective (orbit (r*Q) d β))
    (u : K) (x t : ℕ) (hz : z ∈ μ) :
    (actual (orbit (r*Q) d β) (unpack (r*Q) d ((x+t)%((r*Q)^d-1))) u).eval z =
      table β u x z * (1+β*z)^t := by
  rw [actual_eval p H β u (Nat.mod_lt _ (period_pos p)) hz,add_eval p H hβ hinj u x t hz]

/-- A table need only be specified on the sampled input set. -/
theorem shift_actual_at (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hβ : β^((r*Q)^d)=β) (hinj : Function.Injective (orbit (r*Q) d β))
    {R : K → K} (i : Fin d) (v : ℕ) (hz : z ∈ μ) (he : R z = table β u x z) :
    (actual (orbit (r*Q) d β) (unpack (r*Q) d (shiftExponent (r*Q) r i x v)) u).eval z =
      shift r (orbit (r*Q) d β) R i v z := by
  rw [shift_actual p H hβ hinj u i x v hz,shift_apply,shift_apply,he]

theorem table_nz (p : Size d r Q h) (H : UnitsAt (r*Q) μ)
    (hinj : Function.Injective (orbit (r*Q) d β)) (hu : u ≠ 0)
    (x : ℕ) (hz : z ∈ μ) : table β u x z ≠ 0 :=
  mul_ne_zero hu (pow_ne_zero _ (base_nz p H hinj hz))

end BinaryHermite.Power
