import ECIdentity.Rate
import Mathlib.Data.Fintype.Card

/-!
# A restriction on positive Gaussian windows

Only the real quadratic inequalities, integer separation and the finite
cardinality argument are formalized. Bounds for infinite sums and the
choice of the growing test grid are separate analytic arguments.
-/

namespace ECIdentity.PositiveWindows

/-- The normalized line through two lifts is quadratic in the line parameter. -/
def quad (a b c t : ℝ) := a*t^2+b*t+c

theorem extrapolate (a b c k : ℝ) :
    quad a b c (-k) = (k+1)*(2*k+1)*quad a b c 0 +
      k*(2*k+1)*quad a b c 1 - 4*k*(k+1)*quad a b c (1/2) := by
  unfold quad
  ring

theorem extrapolate_le {a b c k E : ℝ} (hk : 0 ≤ k)
    (hx : quad a b c 0 ≤ E) (hy : quad a b c 1 ≤ E)
    (hm : 0 ≤ quad a b c (1/2)) :
    quad a b c (-k) ≤ (2*k+1)^2*E := by
  rw [extrapolate]
  have x := mul_le_mul_of_nonneg_left hx (show 0 ≤ (k+1)*(2*k+1) by positivity)
  have y := mul_le_mul_of_nonneg_left hy (show 0 ≤ k*(2*k+1) by positivity)
  have z := mul_nonneg (show 0 ≤ 4*k*(k+1) by positivity) hm
  linarith only [x,y,z]

theorem incompatible {a b c k E D : ℝ} (hk : 0 ≤ k)
    (hx : quad a b c 0 ≤ E) (hy : quad a b c 1 ≤ E)
    (hm : 0 ≤ quad a b c (1/2)) (hz : D ≤ quad a b c (-k))
    (gap : (2*k+1)^2*E < D) : False :=
  gap.not_ge (hz.trans (extrapolate_le hk hx hy hm))

/-- Parallelogram law plus comparison to the minimum on a single parity class. -/
theorem parity_cost {p q mid norm minimum : ℝ} (h : p+q = 2*mid+norm/2)
    (hq : q ≤ p) (hm : minimum ≤ mid) :
    minimum+norm/4 ≤ p := by linarith only [h,hq,hm]

theorem pair_cost {p q base norm : ℝ} (h : p+q = 2*base+2*norm) :
    2*Real.exp (-(base+norm)) ≤ Real.exp (-p) + Real.exp (-q) := by
  have hm : 0 ≤ (Real.exp (-p/2)-Real.exp (-q/2))^2 := sq_nonneg _
  rw [sub_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add] at hm
  norm_num at hm
  rw [show 2*(-p/2) = -p by ring, show 2*(-q/2) = -q by ring,
    show -p/2 + -q/2 = -(base+norm) by linarith only [h]] at hm
  linarith only [hm]

theorem box {x y K L : ℤ} (hk : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : (K+1)*x ≤ L) (h2 : (K+1)*y ≤ L) :
    -L ≤ (K+1)*x-K*y ∧ (K+1)*x-K*y ≤ L := by
  have ha := mul_nonneg (show 0 ≤ K+1 by omega) hx
  have hb := mul_nonneg hk hy
  constructor <;> linarith

theorem escapes {x y K : ℤ} (h : (K+1)*x < K*y) :
    (K+1)*x-K*y < 0 := sub_neg.mpr h

theorem odd_midpoint {x y : ℤ} (h : x % 2 = y % 2) :
    2*((x+y)/2) = x+y := by omega

/-- The next odd grid point has at most the claimed affine growth. -/
theorem grid_growth {x y K : ℤ} (hy : K*(y-2) ≤ (K+1)*x) :
    K*(y+2*K) ≤ (K+1)*(x+2*K) := by linarith only [hy]

/-- One choice of a summand and a parity class cannot cover two different
test points if such a collision would give a forbidden quadratic line. -/
theorem no_collision {α β : Type*} (mark : α → β) {k E D : ℝ}
    (hk : 0 ≤ k) (gap : (2*k+1)^2*E < D)
    (line : ∀ x y, mark x = mark y → x ≠ y →
      ∃ a b c, quad a b c 0 ≤ E ∧ quad a b c 1 ≤ E ∧
      0 ≤ quad a b c (1/2) ∧ D ≤ quad a b c (-k)) :
    Function.Injective mark := by
  intro x y eq
  by_contra ne
  obtain ⟨a,b,c,hx,hy,hm,hz⟩ := line x y eq ne
  exact incompatible hk hx hy hm hz gap

theorem test_count {d r m N : ℕ}
    (mark : (Fin d → Fin m) → Fin N × (Fin r → Fin 2))
    (hi : Function.Injective mark) : m^d ≤ N * 2^r := by
  simpa using Fintype.card_le_of_injective mark hi

#print axioms extrapolate
#print axioms extrapolate_le
#print axioms incompatible
#print axioms parity_cost
#print axioms pair_cost
#print axioms box
#print axioms escapes
#print axioms odd_midpoint
#print axioms grid_growth
#print axioms no_collision
#print axioms test_count

end ECIdentity.PositiveWindows
