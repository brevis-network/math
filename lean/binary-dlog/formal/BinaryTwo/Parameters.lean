import BinaryTwo.Basic
import BinaryHermite.Curve

/-!
# Square-field parameters for two-polynomial recovery

The actual auxiliary size is at most 2¹² d². In the geometric application
we require d even and greater than two. The cyclic ordinary trace input
is the same as in the one-polynomial construction.
-/

namespace BinaryTwo

namespace Parameters

def k (d : ℕ) : ℕ := Nat.clog 2 (32*d)
def s (d : ℕ) : ℕ := 2 ^ k d
def q (d : ℕ) : ℕ := s d * s d
abbrev curveOrder := BinaryHermite.Parameters.curveOrder

variable {d : ℕ}

theorem s_lower (d : ℕ) : 32*d ≤ s d := Nat.le_pow_clog (by decide) _

theorem s_upper (hd : 2 ≤ d) : s d < 64*d := by
  have ht : 1 < 32*d := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) ht
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) ht
  unfold s k
  rw [← Nat.succ_pred_eq_of_pos hp, pow_succ', show 64*d=2*(32*d) by ring]
  exact Nat.mul_lt_mul_of_pos_left hl (by decide)

theorem size (hd : 2 ≤ d) : Size d (s d) :=
  ⟨hd, s_lower d, k d, rfl⟩

theorem size_input {n : ℕ} (hn : 4 ≤ n) : Size (2*n) (s (2*n)) :=
  size (by omega)

theorem q_pow (d : ℕ) : q d = 2^(2*k d) := by rw [two_mul, pow_add]; rfl

theorem q_log2 (d : ℕ) : (q d).log2 = 2*k d := by rw [q_pow, Nat.log2_two_pow]

theorem q_bound (hd : 2 ≤ d) : q d ≤ 2^12*d^2 := by
  calc
    _ ≤ (64*d)*(64*d) := Nat.mul_le_mul (s_upper hd).le (s_upper hd).le
    _ = _ := by ring

theorem q_bound_input {n : ℕ} (hn : 4 ≤ n) : q (2*n) ≤ 2^14*n^2 := by
  calc
    _ ≤ 2^12*(2*n)^2 := q_bound (by omega)
    _ = _ := by ring

end Parameters

namespace Size

variable {d s : ℕ} (sz : Size d s)
include sz

theorem power : s = 2^s.log2 := by
  obtain ⟨k, hk⟩ := sz.spow
  rw [hk, Nat.log2_two_pow]

theorem q_power : s*s = 2^(s*s).log2 := by
  obtain ⟨k, hk⟩ := sz.spow
  rw [hk, ← pow_add, Nat.log2_two_pow]

theorem q_log2 : (s*s).log2 = 2*s.log2 := by
  obtain ⟨k, hk⟩ := sz.spow
  rw [hk, ← pow_add, Nat.log2_two_pow, Nat.log2_two_pow, two_mul]

theorem q_lower : 2^10*d^2 ≤ s*s := by
  rw [show 2^10*d^2 = (32*d)*(32*d) by ring]
  exact Nat.mul_le_mul sz.hs sz.hs

theorem d_sq_le : d^2 ≤ s*s :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)^10)).trans sz.q_lower

theorem d_le : d ≤ s*s :=
  (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans sz.d_sq_le

theorem large : 64 ≤ s := by have := sz.hd; have := sz.hs; omega

theorem log_pos : 0 < s.log2 := by
  have hs := sz.large
  by_contra! hn
  have he := sz.power
  rw [Nat.eq_zero_of_le_zero hn, pow_zero] at he
  omega

theorem even : Even s := by
  rw [sz.power]
  exact even_two.pow_of_ne_zero sz.log_pos.ne'

theorem q_even : Even (s*s) := sz.even.mul_right _
theorem curve_order (he : Even d) :
    let m := Parameters.curveOrder d (s*s)
    d ∣ m ∧ 2 ∣ m ∧ s*s+1 ≤ m ∧ m ≤ s*s+d ∧
    Odd (((s*s:ℕ):ℤ)+1-(m:ℤ)) ∧ (((s*s:ℕ):ℤ)+1-(m:ℤ))^2 ≤ 4*((s*s:ℕ):ℤ) := by
  let q := s*s
  let m := Parameters.curveOrder d q
  have hd : 0 < d := by have := sz.hd; omega
  have hdiv : d ∣ m := dvd_mul_right _ _
  have hm : 2 ∣ m := he.two_dvd.trans hdiv
  have hlo : q+1 ≤ m := Nat.lt_mul_div_succ q hd
  have hhi : m ≤ q+d := by
    unfold m Parameters.curveOrder BinaryHermite.Parameters.curveOrder
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le q d) _
  refine ⟨hdiv, hm, hlo, hhi, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := sz.q_even
    obtain ⟨c, hc⟩ := hm
    change Odd (((s*s:ℕ):ℤ)+1-(m:ℤ))
    exact ⟨(b:ℤ)-c, by omega⟩
  · change ((q:ℤ)+1-(m:ℤ))^2 ≤ 4*(q:ℤ)
    have hu : (d:ℤ)^2 ≤ (q:ℤ) := by exact_mod_cast sz.d_sq_le
    have hs := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ m-((q:ℤ)+1))
      (by omega : (m:ℤ)-((q:ℤ)+1) ≤ d) 2
    nlinarith
omit sz
open BinaryHecke BinaryHecke.Model

variable {k : Type*} [Field k] [DecidableEq k] [Fintype k]

theorem choose_ordered_curve (sz : Size d s) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = s*s) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧
      Nat.card W.toAffine.Point = Parameters.curveOrder d (s*s) ∧
      ∃ P : W.toAffine.Point, addOrderOf P = d := by
  obtain ⟨hdv, _, hlo, _, ho, hb⟩ := sz.curve_order he
  have hc : Nat.card k = s*s := Nat.card_eq_fintype_card.trans hk
  apply R.at_order (by have := sz.hd; omega) (by omega) hdv
  · rwa [hc]
  · rwa [hc]

theorem choose_curve (sz : Size d s) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = s*s) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧ 2 ∣ Nat.card W.toAffine.Point ∧
      ∃ P : W.toAffine.Point, addOrderOf P = d := by
  obtain ⟨W, hW, ho, hP⟩ := sz.choose_ordered_curve he R hk
  exact ⟨W, hW, by rw [ho]; exact (sz.curve_order he).2.1, hP⟩


variable {K : Type*} [Field K] [CharP k 2] [CharP K 2] [Fintype K] [DecidableEq K] [Algebra k K]

/-- Obtain the ordinary model together with the Lang orbit and all
coordinates used by the two-polynomial table. -/
theorem choose_model (sz : Size d s) (hd : 2 < d) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = s*s)
    (hK : Fintype.card K = (s*s)^d) :
    ∃ A c : k, ∃ hc : c ≠ 0,
      Kloosterman.count A c = Parameters.curveOrder d (s*s) ∧
      ∃ D : Elliptic.Data (s*s) d (Point K A c) K,
        Nonempty (Anti.Ordinary D (algebraMap k K A) (algebraMap k K c)) ∧
        (algebraMap k K A)^(s*s) = algebraMap k K A ∧
        (algebraMap k K c)^(s*s) = algebraMap k K c ∧
        Finish.Represents D (algebraMap k K A) (algebraMap k K c) (Model.mk A hc) ∧
        D.π = π K A c ∧ D.x = x := by
  obtain ⟨W,hW,hcard,P,hP⟩ := sz.choose_ordered_curve he R hk
  have he' : 2 ∣ Nat.card W.toAffine.Point := hcard.symm ▸ (sz.curve_order he).2.1
  obtain ⟨A,c,hc,ho,hD⟩ := BinaryHermite.Curve.of_point W he' P hP hk hK hd
  exact ⟨A,c,hc,ho.trans hcard,hD⟩

end Size
end BinaryTwo
