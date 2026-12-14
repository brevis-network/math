import BinaryLog.Select
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Frobenius orbit for the Kummer family

Here `s = 2^a`, `q = s²`, and `b*j = q-1`. In the ambient field take
`θ` with `θ^(q-1)` of order `q-1`, and `ω` of degree two over the field
of order `q`. We prove the fractional linear transform of `θ^j` has
Frobenius period exactly `4*b` over the field of size `s`.
-/

namespace BinaryKummer.Family

/-- Parameters of the family. The base for the common-power decoder is `s`. -/
structure Parameters (a s q b j : ℕ) : Prop where
  hs : s = 2^a
  hq : q = s^2
  hb : 0 < b
  hj : b*j = q-1
  size : 256 * (4*b)^2 ≤ s

def big (q : ℕ) : ℕ := q^(2*(q-1)) - 1

def small (s b : ℕ) : ℕ := s^(4*b) - 1

def cut (s q b : ℕ) : ℕ := big q / small s b

variable {a s q b j : ℕ}

namespace Parameters

theorem hs3 (p : Parameters a s q b j) : 3 ≤ s := by
  have h1 : 1 ≤ (4*b)^2 := Nat.one_le_pow _ _ (by have := p.hb; omega)
  have := p.size
  omega

theorem hq3 (p : Parameters a s q b j) : 3 ≤ q := by
  rw [p.hq]
  exact p.hs3.trans (Nat.le_self_pow (by decide) _)

theorem hqpow (p : Parameters a s q b j) : q = 2^(a*2) := by
  rw [p.hq,p.hs,pow_mul]

theorem hd (p : Parameters a s q b j) : 3 ≤ 4*b := by have := p.hb; omega

theorem hpos (p : Parameters a s q b j) : 0 < j := by
  have h := p.hj
  have hq := p.hq3
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
  omega

theorem hdiv (p : Parameters a s q b j) : b ∣ q-1 := ⟨j,p.hj.symm⟩

theorem odd (p : Parameters a s q b j) : Odd b := by
  apply Odd.of_dvd_nat _ p.hdiv
  have ha : 0 < a := by
    have h := p.hs3
    by_contra! he
    rw [p.hs, Nat.eq_zero_of_le_zero he, pow_zero] at h
    omega
  have he : Even q := by
    rw [p.hqpow]
    exact Even.pow_of_ne_zero (by exact ⟨1,rfl⟩) (by omega)
  have hh := p.hq3
  rw [Nat.odd_iff]
  rw [Nat.even_iff] at he
  omega

theorem q_small (p : Parameters a s q b j) : s^(4*b) = q^(2*b) := by
  rw [p.hq, ← pow_mul, ← mul_assoc, show 2*2 = 4 by decide]

theorem small_pos (p : Parameters a s q b j) : 0 < small s b := by
  apply Nat.sub_pos_of_lt
  exact Nat.one_lt_pow (by have := p.hd; omega) (by have := p.hs3; omega)

theorem big_pos (p : Parameters a s q b j) : 0 < big q := by
  have hq := p.hq3
  exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))

theorem sub_dvd (p : Parameters a s q b j) : small s b ∣ big q := by
  rw [small, big, p.q_small]
  exact Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.mul_dvd_mul_left 2 p.hdiv)

theorem cut_mul (p : Parameters a s q b j) : cut s q b * small s b = big q :=
  Nat.div_mul_cancel p.sub_dvd

theorem cut_pos (p : Parameters a s q b j) : 0 < cut s q b :=
  Nat.pos_of_mul_pos_right (p.cut_mul.symm ▸ p.big_pos)

theorem base_dvd (_p : Parameters a s q b j) : q^2-1 ∣ big q :=
  Nat.pow_sub_one_dvd_pow_sub_one q (dvd_mul_right 2 _)

theorem base_pos (p : Parameters a s q b j) : 0 < q^2 - 1 := by
  exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) (by have := p.hq3; omega))

theorem small_binary (p : Parameters a s q b j) : small s b = 2^(4*a*b)-1 := by
  rw [small,p.hs,← pow_mul,show a*(4*b) = 4*a*b by ring]

theorem input_dvd (p : Parameters a s q b j) {n : ℕ} (hn : n ∣ 4*a*b) :
    2^n-1 ∣ small s b := by
  rw [p.small_binary]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 hn

end Parameters

variable {K : Type*} [Field K] {θ ω : K}

/-- The transform of `α` with parameter `ω`. -/
def frac (q : ℕ) (α ω : K) : K := (ω + α*ω^q)/(1+α)

def beta (q j : ℕ) (θ ω : K) : K := frac q (θ^j) ω

theorem fixed_iter (x : K) {q : ℕ} (hx : x^q = x) (n : ℕ) : x^(q^n) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,hx]

/-- The hypotheses on the Kummer root and the parameter in a common field. -/
structure Pair (q : ℕ) (θ ω : K) : Prop where
  hθ : orderOf (θ^(q-1)) = q-1
  fixed : ω^(q^2) = ω
  moves : ω^q ≠ ω

namespace Pair

theorem alpha_order (p : Parameters a s q b j) (t : Pair q θ ω) :
    orderOf ((θ^(q-1))^j) = b := by
  have hv : j ∣ orderOf (θ^(q-1)) := by
    rw [t.hθ,← p.hj]
    exact dvd_mul_left _ _
  rw [orderOf_pow_of_dvd p.hpos.ne' hv,t.hθ,← p.hj,Nat.mul_div_cancel _ p.hpos]

theorem theta_nonzero (p : Parameters a s q b j) (t : Pair q θ ω) : θ ≠ 0 := by
  have hq := p.hq3
  intro hz
  have h := t.hθ
  rw [hz, zero_pow (by omega : q-1 ≠ 0), orderOf_zero] at h
  omega

theorem alpha_ne_one (p : Parameters a s q b j) (t : Pair q θ ω) : θ^j ≠ 1 := by
  have hq := p.hq3
  intro he
  have h := t.hθ
  have hu : θ^(q-1) = 1 := by rw [← p.hj, Nat.mul_comm, pow_mul, he, one_pow]
  rw [hu, orderOf_one] at h
  omega

theorem denominator [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω) :
    1+θ^j ≠ 0 := by
  intro he
  apply t.alpha_ne_one p
  simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right he

theorem alpha_power (p : Parameters a s q b j) (t : Pair q θ ω) (i : ℕ) :
    (θ^j)^(q^i) = ((θ^(q-1))^j)^i * θ^j := by
  have hq : 0 < q := by have := p.hq3; omega
  have hθq : θ^q = θ^(q-1) * θ := by rw [← pow_succ,Nat.sub_add_cancel hq]
  have hf : (θ^(q-1))^q = θ^(q-1) := by
    have hord := pow_orderOf_eq_one (θ^(q-1))
    rw [t.hθ] at hord
    calc
      _ = (θ^(q-1))^(q-1) * θ^(q-1) := by rw [← pow_succ,Nat.sub_add_cancel hq]
      _ = _ := by rw [hord,one_mul]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ q, pow_mul, ih, mul_pow, pow_right_comm _ i, pow_right_comm _ j q,
      hf, pow_right_comm θ j, hθq, mul_pow, pow_succ, mul_assoc]

theorem alpha_fixed (p : Parameters a s q b j) (t : Pair q θ ω) :
    (θ^j)^(q^b) = θ^j := by
  rw [t.alpha_power p, ← t.alpha_order p, pow_orderOf_eq_one, one_mul]

theorem alpha_period (p : Parameters a s q b j) (t : Pair q θ ω) {r : ℕ}
    (he : (θ^j)^(q^r) = θ^j) : b ∣ r := by
  rw [t.alpha_power p] at he
  have hpow : ((θ^(q-1))^j)^r = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero j (t.theta_nonzero p))
    rw [he,one_mul]
  rw [← t.alpha_order p]
  exact orderOf_dvd_of_pow_eq_one hpow

theorem frac_inj (t : Pair q θ ω) {x y : K} (hx : 1+x ≠ 0) (hy : 1+y ≠ 0)
    (he : frac q x ω = frac q y ω) : x = y := by
  rw [frac, frac, div_eq_div_iff hx hy] at he
  have hz : (x-y)*(ω^q-ω) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr t.moves))

theorem omega_half (p : Parameters a s q b j) (t : Pair q θ ω) : ω^(q^b) = ω^q := by
  obtain ⟨r,hr⟩ := p.odd
  rw [hr,pow_succ,pow_mul q 2 r,pow_mul, fixed_iter ω t.fixed r]

theorem beta_power [CharP K 2] (p : Parameters a s q b j) (θ ω : K) (r : ℕ) :
    (beta q j θ ω)^(q^r) = frac q ((θ^j)^(q^r)) (ω^(q^r)) := by
  have hp : q^r = 2^(a*2*r) := by rw [p.hqpow, ← pow_mul (2:ℕ) (a*2) _]
  unfold beta frac
  rw [hp, div_pow, add_pow_char_pow, add_pow_char_pow, one_pow, mul_pow, pow_right_comm ω q]

theorem beta_half [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω) :
    (beta q j θ ω)^(q^b) ≠ beta q j θ ω := by
  intro he
  have hω : (ω^q)^q = ω := by rw [← pow_mul, ← sq]; exact t.fixed
  rw [beta_power p, t.alpha_fixed p, t.omega_half p, beta, frac, frac,
    hω, (div_left_inj' (t.denominator p))] at he
  have hz : (1-θ^j)*(ω^q-ω) = 0 := by linear_combination he
  exact (mul_ne_zero (sub_ne_zero.mpr (t.alpha_ne_one p).symm)
    (sub_ne_zero.mpr t.moves)) hz

theorem beta_fixed [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω) :
    (beta q j θ ω)^(s^(4*b)) = beta q j θ ω := by
  have ha : (θ^j)^(q^(2*b)) = θ^j := by
    rw [mul_comm 2 b, pow_mul]
    exact fixed_iter _ (t.alpha_fixed p) 2
  have hw : ω^(q^(2*b)) = ω := by
    rw [pow_mul]
    exact fixed_iter _ t.fixed b
  rw [p.q_small,beta_power p,ha,hw]
  rfl

theorem beta_ne_zero [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω) :
    beta q j θ ω ≠ 0 := by
  intro he
  apply t.beta_half p
  rw [he,zero_pow (pow_ne_zero _ (by have := p.hq3; omega))]

/-- Any returning index for the small Frobenius is divisible by `b`.
Taking the fourth iterate fixes the parameter and exposes the Kummer root. -/
theorem beta_period_dvd [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω)
    {r : ℕ} (he : (beta q j θ ω)^(s^r) = beta q j θ ω) : b ∣ r := by
  have h4 : (beta q j θ ω)^(q^(2*r)) = beta q j θ ω := by
    rw [show q^(2*r) = (s^r)^4 by rw [p.hq, ← pow_mul, ← pow_mul]; ring_nf]
    exact fixed_iter _ he 4
  have hω : ω^(q^(2*r)) = ω := by rw [pow_mul]; exact fixed_iter _ t.fixed r
  rw [beta_power p,hω] at h4
  have hden : 1 + (θ^j)^(q^(2*r)) ≠ 0 := by
    have hp : q^(2*r) = 2^(a*2*(2*r)) := by rw [p.hqpow, ← pow_mul (2:ℕ) (a*2) _]
    rw [hp, ← one_pow (2^(a*2*(2*r))), ← add_pow_char_pow]
    exact pow_ne_zero _ (t.denominator p)
  have ha := t.frac_inj hden (t.denominator p) h4
  exact (Nat.coprime_two_right.mpr p.odd).dvd_of_dvd_mul_left (t.alpha_period p ha)

/-- No proper positive iterate returns the transformed point. -/
theorem beta_avoids [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω)
    (r : ℕ) (hr : 0 < r) (hr' : r < 4*b) :
    (beta q j θ ω)^(s^r) ≠ beta q j θ ω := by
  intro he
  obtain ⟨i,hi⟩ := t.beta_period_dvd p he
  have hip : 0 < i := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hi
    omega
  have hi4 : i < 4 := by
    rw [hi,mul_comm 4 b] at hr'
    exact Nat.lt_of_mul_lt_mul_left hr'
  have hh : (beta q j θ ω)^(s^(2*b)) ≠ beta q j θ ω := by
    rw [pow_mul,← p.hq]
    exact t.beta_half p
  have hn : (beta q j θ ω)^(s^b) ≠ beta q j θ ω := by
    intro hb
    apply hh
    rw [mul_comm 2 b,pow_mul]
    exact fixed_iter _ hb 2
  rcases show i=1 ∨ i=2 ∨ i=3 by omega with h | h | h
  · rw [hi,h,mul_one] at he
    exact hn he
  · rw [hi,h,mul_comm b 2] at he
    exact hh he
  · have hper := t.beta_fixed p
    rw [show 4*b = r+b by rw [hi,h]; ring, pow_add, pow_mul,he] at hper
    exact hn hper

theorem inverse_orbit [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω) :
    Function.Injective (fun i : Fin (4*b) => (beta q j θ ω)⁻¹ ^ (s^i.val)) := by
  intro i i' he
  apply BinaryLog.Select.injective_of_avoids (beta q j θ ω) p.hs (t.beta_avoids p)
  simpa only [inv_pow, inv_inj] using he

theorem inverse_fixed [CharP K 2] (p : Parameters a s q b j) (t : Pair q θ ω) :
    (beta q j θ ω)⁻¹ ^ (s^(4*b)) = (beta q j θ ω)⁻¹ := by
  rw [inv_pow,t.beta_fixed p]

end Pair

end BinaryKummer.Family
