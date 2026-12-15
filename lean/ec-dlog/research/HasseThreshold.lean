import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Local exponent and counting lemmas. Analytic estimates and the
   extractor theorem enter as hypotheses outside this file. -/
namespace ECIdentity.HasseThreshold

theorem frequencyRange (a b w h s : ℝ) (ha : a ≤ 1/2 - s)
    (hw : w ≤ s/100) (hh : h ≤ a+b-1/2+w+s/100) :
    h-b ≤ -(98/100)*s := by linarith

theorem secondTerm (a b w s : ℝ) (ha : a ≤ 1/2 - s) (hb : b ≤ 1/4)
    (hw : w ≤ s/100) : a+2*b-1+w ≤ -(99/100)*s := by linarith

theorem thirdExpand (j t d : ℝ) :
    let k := 1/2-(j+1)*d
    let l := 1/2+d
    k-1/2+4*(l-k)*(1/4-t) = d*(1-4*t*(j+2)) := by
  dsimp
  ring

theorem thirdMargin (j t d s : ℝ) (ht : 0 < t) (hj : 1 ≤ 2*t*j)
    (hd : 0 ≤ d) (hs : 1000*s ≤ d) :
    d*(1-4*t*(j+2))+8*s ≤ -992*s := by
  have g : 1-4*t*(j+2) ≤ -1 := by linarith
  linarith [mul_le_mul_of_nonneg_left g hd]

theorem thirdTerm (a b h w k l t s : ℝ)
    (ha : 1/2-2*s ≤ a) (hb : b ≤ 1/4-t) (hh : h ≤ b)
    (hw : 0 ≤ w) (hs : 0 ≤ s) (hk : 0 ≤ k) (hk' : k ≤ 1/2) (hl : 1/2 ≤ l) :
    (1+2*k)*(1-w)+4*l*h-(3+2*k)*a-4*k*b ≤
      k-1/2+4*(l-k)*(1/4-t)+8*s := by
  have hlp : 0 ≤ l := by linarith
  have hdiff : 0 ≤ l-k := by linarith
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 3+2*k by linarith),
    mul_le_mul_of_nonneg_left hh hlp, mul_le_mul_of_nonneg_left hb hdiff,
    mul_nonneg hk hw, mul_le_mul_of_nonneg_right hk' hs]

theorem fourthTerm (a b h w k l s : ℝ)
    (ha : 1/2-2*s ≤ a) (hb : b ≤ 1/4) (hh : h ≤ b)
    (hw : 0 ≤ w) (hw' : w ≤ s/100) (hs : 0 ≤ s)
    (hk : 0 ≤ k) (hk' : k ≤ 1/2) (hl : 1/2 ≤ l) (hl' : l ≤ 2/3) :
    (2*k-2*l)*(1-w)+(2*l-1)*h+(2*l-2*k-2)*a+(6*l-1-4*k)*b ≤
      l-3/2+2*(s/100)+4*s := by
  have h₁ : 0 ≤ 2*l-1 := by linarith
  have h₂ : 0 ≤ 8*l-4*k-2 := by linarith
  have h₃ : 0 ≤ 2-2*l+2*k := by linarith
  have h₄ : 0 ≤ 2*l-2*k := by linarith
  have h₅ : 2*l-2*k ≤ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_left ha h₃, mul_le_mul_of_nonneg_left hb h₂,
    mul_le_mul_of_nonneg_left hh h₁, mul_nonneg h₄ hs,
    mul_le_mul_of_nonneg_right h₅ hw]

theorem commonSaving (R d s : ℝ) (hs : 0 ≤ s)
    (hd' : d ≤ 5) (hr : R ≤ -(7/5)*s) :
    R+d*(s/100) ≤ -d*s/4 := by
  linarith [mul_le_mul_of_nonneg_right hd' hs]

theorem firstSaving (R s : ℝ) (hs : 0 ≤ s) (hr : R ≤ -(98/100)*s) :
    R+2*(s/100) ≤ -2*s/4 := by linarith

theorem blockBound (a b t s e : ℝ)
    (ha : 1/2-2*s ≤ a) (hb : 1/4-2*t ≤ b)
    (he : e ≤ t) (hs : s ≤ t) : 1-(a+b)+e ≤ 1/4+5*t := by linarith

theorem chart {R : Type*} [CommRing R] (a x y b c : R) (he : y^2=x^3+a*x+b) (hc : c*y=x) :
    c^3*y=c^2*x ∧ (c^2*x)^2=(c^2*x)^3+(c^4*a)*(c^2*x)+c^6*b := by
  have eq : c^3*y=c^2*x := by rw [← hc]; ring
  refine ⟨eq, ?_⟩
  calc
    (c^2*x)^2 = (c^3*y)^2 := by rw [eq]
    _ = c^6*y^2 := by ring
    _ = _ := by rw [he]; ring

theorem biasMiss (P μ eps : ℝ) (hp : 0 < μ)
    (v : P*μ^2 ≤ eps^2*μ*(1-μ)) : P*μ ≤ eps^2 := by
  apply le_of_mul_le_mul_right _ hp
  linarith [sq_nonneg (eps*μ)]

theorem extractionGap (p : ℝ) (small : p ≤ 1/4)
    (close : 1-p ≤ 1/4) : False := by linarith

theorem capacity (β : ℝ) (hb : β < 4/25) :
    2*β+33/50 < 98/100 ∧ (1-(1:ℝ)/50)*(33/50) > 2*(8/25) := by
  constructor <;> linarith

theorem costs :
    12*((1:ℝ)/4+5/2500) < (174/100:ℝ)^2 ∧
    12*((759:ℝ)/5000) < (135/100:ℝ)^2 ∧ (22/10:ℝ)^2 < 12 := by
  constructor
  · norm_num
  · constructor <;> norm_num

#print axioms frequencyRange
#print axioms secondTerm
#print axioms thirdExpand
#print axioms thirdMargin
#print axioms thirdTerm
#print axioms fourthTerm
#print axioms commonSaving
#print axioms firstSaving
#print axioms blockBound
#print axioms chart
#print axioms biasMiss
#print axioms extractionGap
#print axioms capacity
#print axioms costs
end ECIdentity.HasseThreshold
