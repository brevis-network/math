import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finding one exceptional divisor and reducing the number of long windows. -/
namespace ECIdentity.IsolatedProbes
open Finset

theorem multiple_in_short_interval (i b f : ℕ) (h : b ∣ i)
    (hpos : 0<i) (hmin : f≤b) (hmax : i<2*f) : i=b := by
  obtain ⟨a,e⟩:=h
  have hsmall : a<2 := by
    by_contra! hl
    have hh:=Nat.mul_le_mul_left b hl
    rw [←e, Nat.mul_comm b 2] at hh
    omega
  have ha : a=1 := by
    have hne : a≠0 := by
      intro eq
      rw [eq, Nat.mul_zero] at e
      omega
    omega
  rw [e,ha,Nat.mul_one]

theorem proper_half (M b : ℕ) (h : b ∣ M) (hlt : b<M) : 2*b≤M := by
  obtain ⟨a,e⟩:=h
  have hmin : 2≤a := by
    by_contra! hsmall
    have ha : a=0 ∨ a=1 := by omega
    rcases ha with ha|ha
    · rw [ha,Nat.mul_zero] at e
      omega
    · rw [ha,Nat.mul_one] at e
      omega
  rw [Nat.mul_comm,e]
  exact Nat.mul_le_mul_left b hmin

theorem exceptional_divisor {R : Type*} (F : ℕ → R) (i f M : ℕ)
    (hgcd : F i=F (Nat.gcd i M)) (hf : f ∣ M) (hfM : f<M)
    (hmin : ∀ b, b ∣ M → 1<b → b<M → F b≠F 1 → f≤b)
    (hpos : 0<i) (hmax : i<2*f) (he : F i≠F 1) :
    i ∣ M ∧ 1<i ∧ i<M := by
  have hiM := lt_of_lt_of_le hmax (proper_half _ _ hf hfM)
  have he' : F (Nat.gcd i M)≠F 1 := hgcd ▸ he
  have hid := Nat.gcd_dvd_left i M
  have hmd := Nat.gcd_dvd_right i M
  have hpos' := Nat.gcd_pos_of_pos_left M hpos
  have hle := Nat.le_of_dvd hpos hid
  have hne : Nat.gcd i M≠1 := by
    intro e
    exact he' (congrArg F e)
  have hgt : 1<Nat.gcd i M := by omega
  have hmin' := hmin _ hmd hgt (lt_of_le_of_lt hle hiM) he'
  have eq := multiple_in_short_interval i _ f hid hpos hmin' hmax
  exact ⟨eq.symm ▸ hmd,lt_of_lt_of_eq hgt eq.symm,hiM⟩

theorem center_inside (q s f c e : ℤ) (hq : 0<q) (hs : 1≤s)
    (hf : 8*s*q≤f) (hd : -q≤2*(c-f)) (hu : 2*(c-f)≤q)
    (hl : -(s*q)≤e) (hr : e≤s*q) : 0<c+e ∧ c+e<2*f := by
  have hsq : q≤s*q := by simpa using mul_le_mul_of_nonneg_right hs hq.le
  constructor <;> linarith

theorem midpoint_strict (a b m : ℤ) (heq : a+b=2*m) (hne : a≠b) :
    2*m^2<a^2+b^2 := by
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hj : (a+b)^2=(2*m)^2 := congrArg (fun t : ℤ => t^2) heq
  nlinarith

theorem midpoint_weak (a b m : ℤ) (heq : a+b=2*m) :
    2*m^2≤a^2+b^2 := by
  have h := sq_nonneg (a-b)
  have hj : (a+b)^2=(2*m)^2 := congrArg (fun t : ℤ => t^2) heq
  nlinarith

section Sum
variable {ι R : Type*} [AddCommGroup R]

theorem unique_label (T : Finset ι) (w : ι → R) (v : ι)
    (hv : v ∈ T) (h : w v≠0) (hz : ∀ i ∈ T, i ≠ v → w i=0) :
    ∑ i ∈ T, w i ≠ 0 := by
  rw [sum_eq_single_of_mem v hv hz]
  exact h

theorem extract (T : Finset ι) (w : ι → R) (h : ∑ i ∈ T, w i≠0) :
    ∃ i ∈ T, w i≠0 := by
  by_contra! e
  exact h (sum_eq_zero e)

theorem subtract_center (T : Finset ι) (w v : ι → R) :
    (∑ i ∈ T, w i)-(∑ i ∈ T, v i) = ∑ i ∈ T, (w i-v i) :=
  (Finset.sum_sub_distrib w v).symm
end Sum

theorem carry (a b j h B : ℤ) :
    (a+B*h)+B*(b-h+B*j)=a+B*b+B^2*j := by ring

theorem frequency_phase (x a b d : ℤ) :
    (x+a)^2+b*(x+a)+d-(x^2+b*x+d)=2*a*x+a^2+b*a := by ring

theorem new_bound (a : ℚ) : 8*(1/2+a)=4+8*a := by ring

theorem gain (a : ℚ) : 8*(1+a)-8*(1/2+a)=4 := by ring

theorem targets :
    8*(1/2+3/4:ℚ)=10 ∧ 8*(1/2+5/8:ℚ)=3^2 ∧
    8*(1/2+1/2:ℚ)=8 ∧ 8*(1/2+1/4:ℚ)=6 := by norm_num

#print axioms multiple_in_short_interval
#print axioms proper_half
#print axioms exceptional_divisor
#print axioms center_inside
#print axioms midpoint_strict
#print axioms midpoint_weak
#print axioms unique_label
#print axioms extract
#print axioms subtract_center
#print axioms carry
#print axioms frequency_phase
#print axioms new_bound
#print axioms gain
#print axioms targets
end ECIdentity.IsolatedProbes
