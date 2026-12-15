import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Low degree identities and numerical bounds used in overlap-fibres.md and
overlap-seeds.md. Does not assume a formalization of the covering curves. -/
namespace ECIdentity.OverlapFibres

section Coefficients
variable {K : Type*} [CommRing K]

def cubic (a b x : K) := x^3 + a*x+b
def nodal (r x : K) := (x-r)^2*(x+2*r)
def lin (a r : K) := a+3*r^2
def off (b r : K) := b-2*r^3
def delta (a b : K) := -4*a^3-27*b^2
def mid (a b r : K) := 8*a^3+36*a^2*r^2+27*b^2-108*b*r^3
def qform (a b r u : K) := delta a b + mid a b r * u -4*(lin a r)^3 * u^2

theorem line (a b r x : K) :
    cubic a b x - nodal r x = lin a r * x + off b r := by
  unfold cubic nodal lin off
  ring

theorem branch (a b r u : K) :
    delta (a-u*lin a r) (b-u*off b r) = (1-u) * qform a b r u := by
  unfold qform mid delta lin off
  ring

theorem at_one (a b r : K) :
    qform a b r 1 = -108*r^3 * cubic a b r := by
  unfold qform mid delta lin cubic
  ring

theorem discr (a b r : K) :
    (mid a b r)^2+16*(lin a r)^3*delta a b =
       -27*(2*a*r+3*b)^3*(8*r^3+2*a*r-b) := by
  unfold mid lin delta
  ring

theorem resultant (a b r : K) :
    (off b r)^3+a*off b r*(lin a r)^2-b*(lin a r)^3 =
    -(cubic a b r)^2*(8*r^3+2*a*r-b) := by
  unfold cubic lin off
  ring

theorem pole (a b r : K) :
    8*r^3+2*a*r-b = -cubic a b (-2*r) := by unfold cubic; ring

theorem fibre (a b r x y u : K) (pts : y^2 = cubic a b x)
    (project : cubic a b x = u*(lin a r*x+off b r)) :
    nodal r x = (u-1)*(lin a r*x+off b r) ∧ y^2 = u*(lin a r*x+off b r) := by
  constructor
  · calc
      nodal r x = cubic a b x - (cubic a b x - nodal r x) := by ring
      _ = cubic a b x - (lin a r*x+off b r) := by rw [line]
      _ = _ := by rw [project]; ring
  · exact pts.trans project

theorem common_root (u s w y f D : K) (base : y^2 = u*D)
    (eqn : u*w^2 = u+s-1) (n : f=(u-1)*D) :
    (y*w)^2 = f+s*D := by
  rw [mul_pow, base, n, mul_right_comm u D, eqn]
  ring

theorem nodal_scale (x r v : K) (scale : v^2=12*r) :
    4*nodal r x = 4*(x-r)^3 + v^2*(x-r)^2 := by
  rw [scale]
  unfold nodal
  ring

end Coefficients

theorem shift_floor (x y : ℝ) (i j k : ℤ)
    (hx : (i:ℝ) ≤ x) (hx' : x < i+1) (hy : (j:ℝ) ≤ y) (hy' : y < j+1)
    (hz : (k:ℝ) ≤ x+y) (hz' : x+y < k+1) :
    i+j = k ∨ i+j = k-1 := by
  have lo : k-2 < i+j := by
    have h : (k:ℝ)-2 < i+j := by linarith
    exact_mod_cast h
  have hi : i+j < k+1 := by
    have h : (i:ℝ)+j < k+1 := by linarith
    exact_mod_cast h
  omega

theorem projection {G J : Type*} [AddCommGroup G] [AddCommGroup J] {V : Type*} [Zero V]
    (push : J →+ G) (pull : G →+ J) (M : ℤ)
    (proj : ∀ T, push (pull T) = M • T)
    (chi : G → V) (T : G) (hnz : chi (M • T) ≠ 0) :
    ∃ U, chi (push U) ≠ 0 := by
  exact ⟨pull T, by rw [proj]; exact hnz⟩

theorem sign_flip {G J : Type*} [AddCommGroup G] [AddCommGroup J]
    (push : J →+ G) (pull : G →+ J) (flip : J →+ J)
    (hpush : ∀ U, push (flip U) = -push U)
    (hpull : ∀ T, flip (pull T) = pull T) (T : G) :
    push (pull T) + push (pull T) = 0 := by
  have h:=hpush (pull T)
  rw [hpull] at h
  exact eq_neg_iff_add_eq_zero.mp h

theorem square_bias (x b : ℝ) (lo : -b ≤ x) (hi : x ≤ b) : x*x ≤ b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ b+x by linarith)]

theorem two_samples (q total fibres good : ℝ)
    (hq : 0 ≤ q) (hn : q/2 ≤ total) (hh : total^2/2 ≤ good*fibres^2) :
    q^2/8 ≤ good*fibres^2 := by nlinarith

theorem missing (mean prob : ℝ) (hm : 32 ≤ mean)
    (hp : prob*mean^2 ≤ mean) : prob ≤ 1/32 := by
  have hs : 0 < mean := by linarith
  have h : prob*mean ≤ 1 := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith
  by_contra! hz
  nlinarith

theorem extractor (failure bound : ℝ) (hf : failure ≤ 1/32)
    (hb : bound ≤ failure + 1/4) : bound < 1 := by linarith

#print axioms line
#print axioms branch
#print axioms at_one
#print axioms discr
#print axioms resultant
#print axioms pole
#print axioms fibre
#print axioms common_root
#print axioms nodal_scale
#print axioms shift_floor
#print axioms projection
#print axioms sign_flip
#print axioms square_bias
#print axioms two_samples
#print axioms missing
#print axioms extractor
end ECIdentity.OverlapFibres
