import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Local estimates for the small vector space of centres and common columns. -/
namespace ECIdentity.DenseFibres

theorem small_rank (d h t : ℕ) (h4 : 4 ∣ h) (t4 : t ≤ 4)
    (loss : h+1 ≤ t*d+t) : h ≤ 4*d := by
  have hle:=Nat.mul_le_mul_right d t4
  omega

theorem pair_bound (n b D T : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ D) (ht : 0 ≤ T)
    (cnt : n^2 ≤ b*n+2*D^2*T^2) : n ≤ b+2*D*T := by
  by_contra! H
  have h : 0 ≤ D*T := mul_nonneg hd ht
  have hh : 4*(D*T)^2 < n*(n-b) := by
    have h1 : 2*(D*T) < n := by linarith
    have h2 : 2*(D*T) < n-b := by linarith
    rw [show 4*(D*T)^2 = (2*(D*T))*(2*(D*T)) by ring]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1.le (by linarith)) (mul_lt_mul_of_pos_left h2 (by linarith))
  nlinarith [sq_nonneg (D*T)]

theorem translation (n a b d T : ℝ) (hn : 0 ≤ n) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ht : 0 ≤ T) (stab : b ≤ a) (cnt : n^2 ≤ b*n+2*d^2*T^2) :
    n ≤ a+2*d*T := by
  apply pair_bound _ _ _ _ ha hd ht
  linarith [mul_le_mul_of_nonneg_right stab hn]

theorem integral_floor (a b w : ℕ) (hm : 2*b ≤ a)
    (f : w*b ≤ a) (g : a < (w+1)*b) : 2 ≤ w ∧ w*b ≤ a := by
  constructor
  · by_contra! h
    have :=Nat.mul_le_mul_right b (show w+1 ≤ 2 by omega)
    omega
  · exact f

theorem factor (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 6)
    (hy : 0 ≤ y) (hy' : y ≤ 6) :
    1/2 ≤ 1-x*y/72 ∧ 1-x*y/72 ≤ 1 := by
  constructor
  · linarith [mul_le_mul hx' hy' hy (show (0:ℝ) ≤ 6 by norm_num)]
  · linarith [mul_nonneg hx hy]

theorem markov (w p b v : ℝ) (hp : 0 < p) (hw : w ≤ v)
    (hm : b*p ≤ w) : b ≤ v/p := (le_div_iff₀ hp).mpr (hm.trans hw)

theorem factor_error (x e : ℝ) (he : 0 ≤ e) (small : e ≤ 1)
    (left : 1-e ≤ x) (right : x ≤ 1+e) : -3*e ≤ x^2-1 ∧ x^2-1 ≤ 3*e := by
  constructor
  · nlinarith [sq_nonneg (x-1)]
  · nlinarith

theorem expansion (x y : ℝ) :
    (1-x/72)*(1-y/72)=1-(x+y)/72+x*y/72^2 := by ring

theorem exponential_factor : 32*71^256 < (72:ℕ)^256 := by decide

theorem weak_union (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1/4) :
    r^4+4*r^6 ≤ r^3 := by
  have p : 0 ≤ r^3 := pow_nonneg hr _
  have H : r+4*r^3 ≤ 1 := by
    have k : r^3 ≤ (1/4:ℝ)^3 := pow_le_pow_left₀ hr hs 3
    linarith
  nlinarith [mul_le_mul_of_nonneg_left H p]

theorem two_reductions (q w : ℝ) (hp : 0 < q) (hw : q ≤ w) :
    (w/q+1)*q ≤ 2*w := by
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem directory (k n : ℕ) (hk : k ≤ 3*n) : k+5*n ≤ 8*n := by omega

#print axioms small_rank
#print axioms pair_bound
#print axioms translation
#print axioms integral_floor
#print axioms factor
#print axioms markov
#print axioms factor_error
#print axioms expansion
#print axioms exponential_factor
#print axioms weak_union
#print axioms two_reductions
#print axioms directory
end ECIdentity.DenseFibres
