import BinaryCircle.JetRows
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The finite jet tests are exact power series coefficients

Up to order three the four rows compute the coefficients of the
bilinear plane section on any power series lifts of the projective jets.
-/

namespace BinaryCircle.Plane

open PowerSeries

variable {K G : Type*} [Field K]

namespace Jet

noncomputable def pairCoeff (n : ℕ) (U : PowerSeries K × PowerSeries K) : K × K :=
  (coeff n U.1,coeff n U.2)

/-- Both homogeneous components agree through order three. -/
structure Coord (J : Jet K) (U : PowerSeries K × PowerSeries K) : Prop where
  zero : pairCoeff 0 U = J.value
  one : pairCoeff 1 U = J.first
  two : pairCoeff 2 U = J.second
  three : pairCoeff 3 U = J.third

end Jet

namespace Covers

noncomputable def «section» (B : Raw K) (X Y : PowerSeries K × PowerSeries K) : PowerSeries K :=
  C B.e * (X.1*Y.1) + C B.t * (X.1*Y.2) + C B.u * (X.2*Y.1) + C B.f * (X.2*Y.2)

theorem coeff_product (n : ℕ) (X Y : PowerSeries K) :
    coeff n (X*Y) = ∑ i ∈ Finset.range (n+1), coeff i X * coeff (n-i) Y := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i X * coeff j Y) n

theorem coeff_sum (B : Raw K) (X Y : PowerSeries K × PowerSeries K) (n : ℕ) :
    coeff n (Covers.section B X Y) = ∑ i ∈ Finset.range (n+1),
      hit B (segre (Jet.pairCoeff i X) (Jet.pairCoeff (n-i) Y)) := by
  simp only [Covers.section,map_add,coeff_C_mul]
  simp only [coeff_product,hit_segre,Jet.pairCoeff,Finset.mul_sum,Finset.sum_add_distrib]

theorem coeff_section (D : Covers G K) (B : Raw K) (P : G)
    {X Y : PowerSeries K × PowerSeries K}
    (hx : (D.left.jet P).Coord X) (hy : (D.right.jet P).Coord Y)
    {n : ℕ} (hn : n < 4) :
    coeff n (Covers.section B X Y) = hit B (D.row P n) := by
  rw [coeff_sum]
  interval_cases n <;>
    norm_num [Finset.sum_range_succ,row,Jet.row,hit_add,hx.zero,hx.one,hx.two,hx.three,
      hy.zero,hy.one,hy.two,hy.three] <;> ring

end Covers

end BinaryCircle.Plane
