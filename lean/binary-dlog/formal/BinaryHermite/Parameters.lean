import BinaryHermite.Basic
import BinaryHecke.TraceModel
import Mathlib.Data.Nat.Log

/-!
# Quadratic-size Hermite parameters and a point of exact order

The auxiliary cardinality is q = 4 Q². We choose the first multiple of
d strictly above q. Its trace is odd when d is even, and the Hasse
inequality holds. The only external existence hypothesis is an elliptic
curve with the indicated odd trace and a cyclic rational point group.
-/

namespace BinaryHermite

namespace Parameters

def Q (d : ℕ) : ℕ := 2 ^ Nat.clog 2 (256*d)
def r (d : ℕ) : ℕ := 4 * Q d
def q (d : ℕ) : ℕ := r d * Q d
def h (d : ℕ) : ℕ := 2 ^ Nat.clog 2 (2*d+2)
def a (d : ℕ) : ℕ := Nat.clog 2 (256*d) + 1

variable {d : ℕ}

private theorem rounded_lt {m : ℕ} (hm : 1 < m) :
    2 ^ Nat.clog 2 m < 2*m := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hm
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm
  rw [← Nat.succ_pred_eq_of_pos hp, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left hl (by decide)

theorem Q_lower (d : ℕ) : 256*d ≤ Q d :=
  Nat.le_pow_clog (by decide) _

theorem Q_upper (hd : 3 ≤ d) : Q d < 512*d := by
  rw [show 512*d=2*(256*d) by ring]
  exact rounded_lt (by omega)

theorem h_lower (d : ℕ) : 2*d+2 ≤ h d :=
  Nat.le_pow_clog (by decide) _

theorem h_upper (hd : 3 ≤ d) : h d ≤ 5*d := by
  have ht : h d < 2*(2*d+2) := rounded_lt (by omega)
  omega

theorem size (hd : 3 ≤ d) : Size d (r d) (Q d) (h d) where
  hd := hd
  hr := by unfold r; have := Q_lower d; omega
  hQ := Q_lower d
  low := h_lower d
  high := h_upper hd
  rpow := ⟨2 + Nat.clog 2 (256*d), by rw [pow_add]; rfl⟩
  Qpow := ⟨Nat.clog 2 (256*d), rfl⟩
  hpow := ⟨Nat.clog 2 (2*d+2), rfl⟩

theorem sqrt_vals (d : ℕ) : (2^(a d))^2 = q d := by
  unfold a q r Q
  rw [pow_succ]
  ring

theorem q_pow (d : ℕ) : q d = 2^(2*a d) := by
  rw [← sqrt_vals, ← pow_mul, Nat.mul_comm (a d) 2]

theorem q_log2 (d : ℕ) : (q d).log2 = 2*a d := by
  rw [q_pow, Nat.log2_two_pow]

theorem q_bound (hd : 3 ≤ d) : q d ≤ 2^20*d^2 := by
  calc
    _ = 4 * Q d * Q d := rfl
    _ ≤ 4 * (512*d) * (512*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Q_upper hd).le) (Q_upper hd).le
    _ = _ := by ring

theorem q_bound_input {n : ℕ} (hn : 4 ≤ n) : q (2*n) ≤ 2^22*n^2 := by
  calc
    _ ≤ 2^20*(2*n)^2 := q_bound (by omega)
    _ = _ := by ring

/-- The least positive multiple of the point order strictly above q. -/
def curveOrder (d q : ℕ) : ℕ := d*(q/d+1)

end Parameters

namespace Size

variable {d r Q h : ℕ} (sz : Size d r Q h)
include sz

theorem q_power : r*Q = 2^(r*Q).log2 := by
  obtain ⟨i, hi⟩ := sz.rpow
  obtain ⟨j, hj⟩ := sz.Qpow
  rw [hi, hj, ← pow_add, Nat.log2_two_pow]

theorem q_lower : 2^18*d^2 ≤ r*Q := by
  rw [show 2^18*d^2 = (1024*d)*(256*d) by ring]
  exact Nat.mul_le_mul sz.hr sz.hQ

theorem d_sq_le : d^2 ≤ r*Q :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)^18)).trans sz.q_lower

theorem d_le : d ≤ r*Q :=
  (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans sz.d_sq_le

theorem q_even : Even (r*Q) := by
  have ht : 1 < r*Q := lt_of_lt_of_le (by have := sz.hd; omega : 1 < d) sz.d_le
  have hn : (r*Q).log2 ≠ 0 := by
    intro hz
    have he := sz.q_power
    rw [hz, pow_zero] at he
    omega
  rw [sz.q_power]
  exact even_two.pow_of_ne_zero hn

theorem shift_margin : 26*h+4 ≤ Q := by
  have := sz.hd
  have := sz.hQ
  have := sz.high
  omega

theorem curve_order (he : Even d) :
    let m := Parameters.curveOrder d (r*Q)
    d ∣ m ∧ 2 ∣ m ∧ r*Q+1 ≤ m ∧ m ≤ r*Q+d ∧
    Odd (((r*Q:ℕ):ℤ)+1-(m:ℤ)) ∧ (((r*Q:ℕ):ℤ)+1-(m:ℤ))^2 ≤ 4*((r*Q:ℕ):ℤ) := by
  let q := r*Q
  let m := Parameters.curveOrder d q
  have hd : 0 < d := by have := sz.hd; omega
  have hdiv : d ∣ m := dvd_mul_right _ _
  have hm : 2 ∣ m := he.two_dvd.trans hdiv
  have hlo : q+1 ≤ m := Nat.lt_mul_div_succ q hd
  have hhi : m ≤ q+d := by
    unfold m Parameters.curveOrder
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le q d) _
  refine ⟨hdiv, hm, hlo, hhi, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := sz.q_even
    obtain ⟨c, hc⟩ := hm
    change Odd (((r*Q:ℕ):ℤ)+1-(m:ℤ))
    exact ⟨(b:ℤ)-c, by omega⟩
  · change ((q:ℤ)+1-(m:ℤ))^2 ≤ 4*(q:ℤ)
    have hu : (d:ℤ)^2 ≤ (q:ℤ) := by exact_mod_cast sz.d_sq_le
    have hs := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ m-((q:ℤ)+1))
      (by omega : (m:ℤ)-((q:ℤ)+1) ≤ d) 2
    nlinarith

end Size
end BinaryHermite

namespace BinaryHecke.Model

/-- Existence input for the cyclic ordinary isogeny class representative.
The generator condition is stated on the actual Mathlib point group. -/
def RealizesCyclicTraces (k : Type*) [Field k] [DecidableEq k] : Prop :=
  ∀ t : ℤ, Odd t → t^2 ≤ 4*(Nat.card k:ℤ) →
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧
      (Nat.card W.toAffine.Point:ℤ) = (Nat.card k:ℤ)+1-t ∧
      ∃ P : W.toAffine.Point, addOrderOf P = Nat.card W.toAffine.Point

variable {k : Type*} [Field k] [DecidableEq k]

theorem RealizesCyclicTraces.toRealizesTraces (R : RealizesCyclicTraces k) :
    RealizesTraces k := by
  intro t ht hb
  obtain ⟨W, hW, ho, _⟩ := R t ht hb
  exact ⟨W, hW, ho⟩

theorem RealizesCyclicTraces.at_order (R : RealizesCyclicTraces k) {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hdiv : d ∣ m)
    (ht : Odd ((Nat.card k:ℤ)+1-(m:ℤ)))
    (hb : ((Nat.card k:ℤ)+1-(m:ℤ))^2 ≤ 4*(Nat.card k:ℤ)) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧ Nat.card W.toAffine.Point = m ∧
      ∃ P : W.toAffine.Point, addOrderOf P = d := by
  obtain ⟨W, hW, ho, Z, hZ⟩ := R _ ht hb
  have he : Nat.card W.toAffine.Point = m := by omega
  rw [he] at hZ
  have hpos : 0 < m/d := Nat.div_pos (Nat.le_of_dvd hm hdiv) hd
  have hdv : m/d ∣ addOrderOf Z := by rw [hZ]; exact Nat.div_dvd_of_dvd hdiv
  exact ⟨W, hW, he, (m/d) • Z, (addOrderOf_nsmul_of_dvd hpos.ne' hdv).trans
    (by rw [hZ, Nat.div_div_self hdiv hm.ne'])⟩

end BinaryHecke.Model

namespace BinaryHermite.Size

open BinaryHecke

variable {d r Q h : ℕ} {k : Type*} [Field k] [DecidableEq k] [Fintype k]

theorem choose_ordered_curve (sz : Size d r Q h) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = r*Q) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧
      Nat.card W.toAffine.Point = Parameters.curveOrder d (r*Q) ∧
      ∃ P : W.toAffine.Point, addOrderOf P = d := by
  obtain ⟨hdv, _, hlo, _, ho, hb⟩ := sz.curve_order he
  have hc : Nat.card k = r*Q := Nat.card_eq_fintype_card.trans hk
  apply R.at_order (by have := sz.hd; omega) (by omega) hdv
  · rwa [hc]
  · rwa [hc]

theorem choose_curve (sz : Size d r Q h) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = r*Q) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧ 2 ∣ Nat.card W.toAffine.Point ∧
      ∃ P : W.toAffine.Point, addOrderOf P = d := by
  obtain ⟨W, hW, ho, hP⟩ := sz.choose_ordered_curve he R hk
  exact ⟨W, hW, by rw [ho]; exact (sz.curve_order he).2.1, hP⟩

end BinaryHermite.Size
