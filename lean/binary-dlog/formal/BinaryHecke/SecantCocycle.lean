import BinaryHecke.Model
import Mathlib.Tactic.Abel

/-!
# A cocycle for ordinary secant slopes

All formulas are derived from the affine group law in characteristic two.
The cocycle uses only four nonvertical secants and does not require
distinct abscissae for the two increments.
-/

namespace BinaryHecke.SecantCocycle

open BinaryHecke.Model WeierstrassCurve
open scoped WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k}

def slope (U V : Point K A C) : K := (y U+y V)/(x U+x V)

variable (U V T : Point K A C)

omit [CharP K 2] [DecidableEq K] in
theorem symmetric : slope U V = slope V U := by
  rw [slope,slope,add_comm (y U),add_comm (x U)]

omit [DecidableEq K] in
theorem paired :
    slope U V + slope U (-V) = x V / (x U + x V) := by
  rw [slope,slope,x_neg,y_neg,← add_div]
  congr 1
  grind

omit [CharP K 2] [DecidableEq K] in
theorem slope_mul (hne : x U+x V ≠ 0) : slope U V * (x U+x V) = y U + y V :=
  div_mul_cancel₀ _ hne

theorem ordinate (hu : U ≠ 0) (hv : V ≠ 0) (hne : x U+x V ≠ 0) :
    y (U+V)= y U+slope U V*(x U+x (U+V))+x (U+V) := by
  cases U with
  | zero => exact (hu rfl).elim
  | some p w h =>
    cases V with
    | zero => exact (hv rfl).elim
    | some a b g =>
      have hp : p ≠ a := mt CharTwo.add_eq_zero.mpr hne
      rw [Affine.Point.add_of_X_ne hp]
      simp only [slope,x,y,Affine.addY,Affine.negY,Affine.negAddY,Affine.slope_of_X_ne hp,
        curve,Affine.baseChange,baseChange,map,CharTwo.sub_eq_add,CharTwo.neg_eq,
        map_zero,map_one,one_mul]
      ring

theorem reverse (hu : U ≠ 0) (hv : V ≠ 0)
    (hne : x U+x V ≠ 0) (hne' : x (U+V)+x V ≠ 0) :
    slope U V + slope (U+V) (-V) = 1 := by
  have hs : slope U V * (x U+x V)=y U+y V := (secant U V hu hv hne).1
  apply mul_right_cancel₀ hne'
  rw [add_mul,← x_neg V,slope_mul (U+V) (-V) (by rw [x_neg]; exact hne'),x_neg,y_neg,ordinate U V hu hv hne]
  grind

omit [DecidableEq K] in
private theorem line {p a w b A' C' m : K}
    (hu : Kloosterman.eqn A' C' p w) (hv : Kloosterman.eqn A' C' a b)
    (hne : p+a ≠ 0) (hm : m*(p+a)=w+b) :
    (p+a)*m^2+a*m=w+p^2+p*a+a^2+A'*(p+a) := by
  unfold Kloosterman.eqn at hu hv
  apply mul_right_cancel₀ hne
  rw [add_mul,mul_assoc a m,hm]
  have h := congrArg (fun z => z^2) hm
  change (m*(p+a))^2=(w+b)^2 at h
  grind

omit [DecidableEq K] in
private theorem cocycle_algebra {p a b w A' r s u v z z' : K}
    (hr : (p+a)*r^2+a*r=w+p^2+p*a+a^2+A'*(p+a))
    (hs : (p+b)*s^2+b*s=w+p^2+p*b+b^2+A'*(p+b))
    (hz : z=r^2+r+p+a+A') (hz' : z'=s^2+s+p+b+A')
    (hu : u*(z+b)=(r+s)*(p+b)+z)
    (hv : v*(z'+a)=(r+s)*(p+a)+z')
    (hn : z+b ≠ 0) (hn' : z'+a ≠ 0) : u=v := by
  apply mul_right_cancel₀ (mul_ne_zero hn hn')
  rw [← mul_assoc,hu,mul_comm (z+b),← mul_assoc v,hv]
  have h : (a+b)*(z+b)+(r+s)^2*(p+b)+(r+s)*b=0 := by grind
  calc
    _ = ((r+s)*(p+a)+z')*(z+b) + (r+s+1)*((a+b)*(z+b)+(r+s)^2*(p+b)+(r+s)*b) := by
      rw [hz,hz']
      grind
    _ = _ := by rw [h,mul_zero,add_zero]

theorem cocycle (hu : U ≠ 0) (hv : V ≠ 0) (ht : T ≠ 0)
    (huv : x U+x V ≠ 0) (hut : x U+x T ≠ 0)
    (hn : x (U+V)+x T ≠ 0) (hn' : x (U+T)+x V ≠ 0) :
    slope U V+slope (U+V) T = slope U T+slope (U+T) V := by
  have hr : slope U V * (x U+x V)=y U+y V := (secant U V hu hv huv).1
  have hs : slope U T * (x U+x T)=y U+y T := (secant U T hu ht hut).1
  apply cocycle_algebra (line (affine U hu) (affine V hv) huv hr)
    (line (affine U hu) (affine T ht) hut hs)
    (secant U V hu hv huv).2 (secant U T hu ht hut).2 _ _ hn hn'
  · rw [add_mul,slope_mul (U+V) T hn,ordinate U V hu hv huv]
    grind
  · rw [add_mul,slope_mul (U+T) V hn',ordinate U T hu ht hut]
    grind

end BinaryHecke.SecantCocycle
