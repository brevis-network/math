import Mathlib.Data.Rat.Lemmas

/-!
# Exact arithmetic for the fixed ratios of the multitape bound

Only arithmetic is checked here. The derivation of the list of costs,
the matrix multiplication bound, and the implementation on tapes are
mathematical arguments in budget.tex, condense.tex and projector.tex. No asymptotic hypothesis is
encoded as a Lean axiom.
-/

namespace Adaptive.Budget

/-- The small side is c. The other two sides may be interchanged. -/
def rect (a b c : ℚ) : ℚ := a+b+(max 0 ((a+b)*c-a*b))^2/(4*a*b*c)

def mm (a b c : ℚ) : ℚ :=
  if a ≤ b ∧ a ≤ c then rect b c a
  else if b ≤ c then rect a c b
  else rect a b c

/-- Exponent per column after grouping the planes by their first key. -/
def mixed (w δ x y z : ℚ) := 3*x/2 + mm (w-3*x/2) y (z+δ) - δ

def shapeOK (w δ x y z : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 1 ∧ 3*x/2 < w ∧
  1+x/2 ≤ mixed w δ x y z ∧ w+y-δ ≤ mixed w δ x y z ∧
  w+z ≤ mixed w δ x y z

def ω : ℚ := 9/4
def η : ℚ := 774/1000
def ν : ℚ := 7/8

/-- Includes the two initial kernel eliminations and the explicit branch. -/
theorem initial_costs :
    mm 1 1 1 = ω ∧ mm 1 1 (1/2) = 2 ∧
    mm 4 4 (7/2) + 1 = 135/14 ∧
    (3/2) + ω*(7/2) = 75/8 ∧
    9+4*(mm 1 1 ν-2) = 135/14 ∧
    135/14 < (9656/1000 : ℚ) ∧
    (43/20)+(1/2)+mm (7/2) (7/2) (37/20) < 9656/1000 ∧
    shapeOK (134/100) (1/4) (80/100) (19/100) (1/100) ∧
    mixed (134/100) (1/4) (80/100) (19/100) (1/100) = 60804/43225 ∧
    (134/100 : ℚ)+1/16 < 60804/43225 ∧
    4+4*(60804/43225 : ℚ) < 9627/1000 ∧
    4*(60804/43225 : ℚ)+2 < 9 := by
  unfold shapeOK
  decide +kernel

/-- alpha sets the scale. Lower case a, b, u and p are exponents in n,
so b is 4-a, for instance. The last conjunct counts mixed columns. -/
def withinBudget (α δ x y z : ℚ) : Prop :=
  let a := 2*α
  let b := 4-a
  let u := a*η
  let p := 2-α
  let g := mixed 1 δ x y z
  let limit := 10-α
  (0 < δ ∧ 4*δ ≤ p ∧ 2*p = b ∧ 7/2 ≥ b ∧ 7/2 ≤ 4-α) ∧
  shapeOK 1 δ x y z ∧
  (a*(3-η) < 2 ∧ 2*a < 2 ∧ a*(1+η) < 2 ∧ a/3 ≤ b ∧ 5*a/4 ≤ 1) ∧
  (2*(b+u)+2*u/3+1/2 < 9 ∧ 2*(b+u)+a < 9 ∧
   8+a < 9 ∧ 8+2*a/3+α < 9 ∧ 4*g+p+1 < 9) ∧
  (9656/1000 < limit ∧ 6+7*a/2 < 837/100 ∧ 837/100 < limit) ∧
  (a-u+(b+u)*ω+2*u/3+1/2 < limit) ∧
  (a-u+b*ω+2*u+a < limit) ∧
  (b*ω+a+(2*a-u)+a < limit) ∧
  (9+5*a/6 < limit) ∧
  (2*(4-α) = 2*b+a) ∧
  (2*b+a+(4-p) = limit) ∧
  (8+p = limit) ∧
  (4+4*g+a < limit)

set_option maxHeartbeats 2000000

theorem fixed_96618 :
    withinBudget (3382/10000) (4154/10000) (459/1000) (478/1000) (63/1000) ∧
    mixed 1 (4154/10000) (459/1000) (478/1000) (63/1000) =
      8877880545249/7123232480000 ∧
    10-(3382/10000 : ℚ) = 96618/10000 := by
  unfold withinBudget shapeOK
  decide +kernel

/-- Fixed rational dimensions close to the limiting choice.
These ratios avoid any reliance on floating point minimization. -/
def α₀ : ℚ := 33823636519666258943/100000000000000000000
def δ₀ : ℚ := (2-α₀)/4
def u₀ : ℚ := 31150891423856/100000000000000
def x₀ : ℚ := 2*(1-u₀)/3
def y₀ : ℚ := (1-x₀+δ₀)/2
def z₀ : ℚ := y₀-δ₀

theorem fixed_tight :
    withinBudget α₀ δ₀ x₀ y₀ z₀ ∧
    10-α₀ = 966176363480333741057/100000000000000000000 := by
  unfold withinBudget shapeOK
  decide +kernel


/-- A streamed collection of image columns. These are powers of n. -/
theorem panels :
    let σ : ℚ := 1/40
    let γ : ℚ := 519/1000
    let R := 4-σ
    let H := 3+γ
    let ρ := 4/R
    let w := H/R
    let ε := mm ρ 1 w - ρ - 1
    0 < σ ∧ σ < γ ∧ H+σ < R ∧
    1 < ρ ∧ 0 < w ∧ w < 1 ∧ 0 < ε ∧
    1+γ+(4-γ)*ω < 936/100 ∧
    9+γ+σ = 9544/1000 ∧
    1+2*σ+mm 4 R (4-γ) < 966045/100000 ∧
    9+R*ε = 1+σ+mm 4 R H ∧
    1+σ+mm 4 R H < 966112/100000 ∧
    5+(H+σ)*(ω-1) < 944/100 ∧
    966112/100000 < 10-α₀ ∧
    8+γ < 88/10 ∧ 9-γ < 88/10 ∧
    4+R+1 = 8975/1000 ∧ 8+1-σ = 8975/1000 := by
  decide +kernel

/-- The auxiliary CRT pass and the two rectangular product schedules.
The range for a bounds both the rounded and the algebraic choices. -/
theorem condensed :
    let a : ℚ := 67648/100000
    let R : ℚ := 18/31
    let L : ℚ := 7/15
    let D : ℚ := 4/15
    let S := 10*ω-mm 10 10 9
    S = 13/18 ∧
    R = 1-R*S ∧ 1/2 < R ∧ 0 < L ∧ L < 1/2 ∧
    10*R*a < 4 ∧ (2+R)*η < 2 ∧ R*a < 1/2 ∧
    1-D = 11/15 ∧ L+D = 11/15 ∧
    1-L*S+D = 251/270 ∧
    (11/15)*a < 1/2 ∧ 9+(251/270)*a < 963/100 ∧
    1+mm 4 4 (7/2) = 135/14 ∧ 135/14 < 10-α₀ ∧
    4+7/2+2 = (19/2 : ℚ) ∧
    4+4*(ω-2)+(4+1/2) = 19/2 ∧
    8+1/2 = (17/2 : ℚ) ∧
    4+7/2+1 = (17/2 : ℚ) ∧
    4* mixed 1 δ₀ x₀ y₀ z₀ + (2-α₀) + 1 < 17/2 ∧
    4*(60804/43225 : ℚ)+2 < 17/2 := by
  decide +kernel

/-- Two extractions with the same logarithmic number of iterations.
These are the new inequalities needed in projector.tex. -/
theorem projector :
    let τ : ℚ := 486/1000
    let γ := 1-τ
    let σ := γ-τ
    let a : ℚ := 67648/100000
    let r : ℚ := 435/1000
    let D : ℚ := 282/1000
    let p : ℚ := 1864/1000
    let θ := p/(4-τ)
    let w : ℚ := 1345/1000
    let E := mixed w (1/4) (8/10) (19/100) (1/100)
    0 < τ ∧ τ < 1/2 ∧ 0 < σ ∧ γ < 2*τ ∧ γ-2*τ < -σ ∧
    2*γ-2*τ < τ ∧ 1-γ = τ ∧ γ-σ = τ ∧ 8+τ = 8486/1000 ∧
    1+τ+(4-τ)*ω = 93925/10000 ∧ 1+γ+(4-γ)*ω ≤ 93925/10000 ∧
    1+mm 4 4 (4-τ) < 965231/100000 ∧
    1+σ+mm 4 4 (4-γ) < 966145/100000 ∧
    9+γ+σ = 9542/1000 ∧ 9+τ+σ = 9514/1000 ∧
    0 < θ ∧ θ < 1 ∧ 1+(mm 1 1 θ-2)-θ > 0 ∧
    4-p+τ+mm (4-τ) (4-τ) p < 965615/100000 ∧
    (4-τ+p)/4 < w ∧ shapeOK w (1/4) (8/10) (19/100) (1/100) ∧
    E = 16145609/11460800 ∧ w+1/16 < E ∧
    4+4*E < 9636/1000 ∧ 4*E+2 < 8+τ ∧
    18*a/31 < τ ∧ 0 < r ∧ r < 1/2 ∧
    a*max (1-D) (D+r) = 48571264/100000000 ∧
    48571264/100000000 < τ ∧
    9+a*(1+D-r*13/18) < 9655/1000 ∧
    966145/100000 < 10-α₀ := by
  unfold shapeOK
  decide +kernel

#print axioms projector
#print axioms condensed
#print axioms panels

#print axioms initial_costs
#print axioms fixed_96618
#print axioms fixed_tight
end Adaptive.Budget
