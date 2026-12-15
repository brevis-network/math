import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite inequalities for the estimates in four-sevenths.md and nested-blocks.md.
   The analytic inputs, including Ford's bounds, are outside this file. -/
namespace ECIdentity.FourSevenths

theorem taylorRemainder (x d : ℝ) (hd : 2*x ≤ d) : x+(d+1)/2-(d+1) ≤ -1/2 := by
  linarith

theorem activeRows (x i : ℝ) (hx : 0 ≤ x) (hl : 5*x/4 ≤ i) (hr : i ≤ 3*x/2) :
    x/4 ≤ i/4 ∧ x/4 ≤ i-x ∧ x/4 ≤ x-i/2 := by
  constructor
  · linarith
  · constructor <;> linarith

theorem activeCount (x lo hi : ℝ) (hx : 20 ≤ x)
    (hl : lo ≤ 5*x/4+1) (hr : 3*x/2-1 ≤ hi) :
    x/5 ≤ hi-lo+1 := by linarith

theorem gain (x d : ℝ) (hx : 0 < x) (hd : 0 < d) (hle : d ≤ 3*x) :
    -x^2/25+2*(1/1000:ℝ)*d^2/4+x^2/200 ≤ -(3/100:ℝ)*x^2 := by
  have a := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 3*x+d by linarith)
  nlinarith

theorem momentPower (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hle : d ≤ 3*x) :
    2*(4*d^2)^2 ≤ 2592*x^4 := by
  have a := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 3*x+d by linarith)
  have b : d^2 ≤ 9*x^2 := by nlinarith
  have c : 0 ≤ 9*x^2+d^2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr b) c]

theorem rootSaving (x den : ℝ) (h : den ≤ 2592*x^4) :
    den/100000 ≤ (3/100:ℝ)*x^2*x^2 := by nlinarith [sq_nonneg (x^2)]

theorem gramLength (r W L l : ℝ) (h : 10^10 *L^2*l ≤ r^2*W^3) (hr : 0 ≤ r) :
    10^5*r*l*(10^5*L^2) ≤ (r*W)^3 := by
  linarith [mul_le_mul_of_nonneg_left h hr]

theorem gramAbsorb (u n h e : ℝ) (hn : 0 ≤ n) (hu : 0 < u)
    (hb : 2*h*e ≤ u) (hyp : n*u ≤ h*(1+n*e)) : n ≤ 2*h/u := by
  apply (le_div_iff₀ hu).mpr
  linarith [mul_le_mul_of_nonneg_right hb hn]

theorem gramExponents :
    (4:ℝ) - 800 < -400 ∧ (1000:ℝ) + 404 < 1500 ∧
      (10:ℝ)^8 * (10^4)^3 > 4*1500*10^5*10^8 := by
  norm_num

theorem extraMoments (k a b : ℝ) (hk : 100 ≤ k)
    (ha : 3*k/4 ≤ a) (hb : b ≤ 71*k/100+1) : 3*k-400*(a-b) ≤ -9*k := by
  linarith

theorem lowerEndpoint (w : ℝ) : 1-3*w/2 ≤ 2*w-1 ↔ 4/7 ≤ w := by
  constructor <;> intro h <;> linarith

theorem margin (w : ℝ) (h : 4/7 < w) :
    0 < 2*w-1 ∧ 1-3*w/2 < 2*w-1 := by
  constructor <;> linarith

theorem logPowers :
    2*(4/7:ℝ)-1 = 1/7 ∧ 2*(3/7:ℝ) = 3/2-3*(3/7)/2 ∧
    1-4/7+(0:ℝ) = 3/7 ∧ 2-3/7+(0:ℝ) = 11/7 := by
  norm_num

theorem scale (w : ℝ) (h : 4/7 ≤ w) (h' : w ≤ 7/8) :
    16/49 ≤ 4*w/7 ∧ 4*w/7 ≤ 1/2 ∧ w/2 < 4*w/7 ∧ 3*w/7 < 4*w/7 := by
  constructor
  · linarith
  · constructor
    · linarith
    · constructor <;> linarith

theorem secondLog (w : ℝ) : (1-w)*4/7+3/7 = 1-4*w/7 := by ring

theorem timeLevels :
    4/7 * (4/7:ℝ) = 16/49 ∧ (16/49:ℝ) < 1/3 ∧
    4/7 * (7/12:ℝ) = 1/3 ∧ 4/7 * (7/8:ℝ) = 1/2 := by
  norm_num

theorem logLoss (a k j l C : ℝ) (ha : a ≤ k) (hl : 1 ≤ l)
    (hs : 0 ≤ C) (hj : j*l^3 ≤ k) (hk : 0 ≤ k) :
    (a+C*j*l)*l ≤ k*l+C*k := by
  have b : 0 ≤ l := by linarith
  have step : j*l^2 ≤ k := by
    apply le_of_mul_le_mul_right _ (show 0 < l by linarith)
    linarith [mul_nonneg hk (sub_nonneg.mpr hl)]
  linarith [mul_le_mul_of_nonneg_left step hs, mul_le_mul_of_nonneg_right ha b]

#print axioms taylorRemainder
#print axioms activeRows
#print axioms activeCount
#print axioms gain
#print axioms momentPower
#print axioms rootSaving
#print axioms gramLength
#print axioms gramAbsorb
#print axioms gramExponents
#print axioms extraMoments
#print axioms lowerEndpoint
#print axioms margin
#print axioms logPowers
#print axioms scale
#print axioms secondLog
#print axioms timeLevels
#print axioms logLoss
end ECIdentity.FourSevenths
