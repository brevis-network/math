import BinaryHecke.SlopeFractions

/-!
# The affine addition and negation identities for the target

The map is defined by its two rational expressions away from the kernel.
It is invariant on the cosets. For two distinct cosets up to sign, both
coordinates satisfy the target chord formulas. A degenerate third
intersection is included in the ordinate calculation.
-/

namespace BinaryHecke.TargetLaw

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.SecantCocycle
  BinaryHecke.KernelOutside BinaryHecke.ParityKernel BinaryHecke.OrbitWeights
  BinaryHecke.QuotientCoordinates BinaryHecke.SlopeOrbit BinaryHecke.SlopeFractions

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ} {Q U V : Point K A C}

variable (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

include hQ in
omit [CharP K 2] in
theorem X_shift (U : Point K A C) (i : ℕ) : X Q n (U+i • Q) = X Q n U :=
  cosetSum_shift x Q U hQ i

include hn hQ in
theorem Y_shift (hu : Outside Q U) (i : ℕ) : Y Q n (U+i • Q) = Y Q n U := by
  rw [Y,slope_shift hn hQ hu,X_shift hQ,odd_shift_all hQ,Y]
  grind

include hn hQ in
theorem X_neg (hu : Outside Q U) : X Q n (-U) = X Q n U := by
  rw [whole_eq _ _ hn hQ (hu.neg (by omega) hQ),whole_eq _ _ hn hQ hu,x_neg]

include hn hQ in
theorem slope_neg (hu : Outside Q U) : slopeSum Q n (-U) = slopeSum Q n U + 1 := by
  have hx := (outside Q U hn hQ hu).1
  rw [slopeSum,slopeSum,x_neg,y_neg]
  field_simp
  ring

include hn hQ in
theorem Y_neg (hu : Outside Q U) : Y Q n (-U) = Y Q n U + X Q n U := by
  rw [Y,slope_neg hn hQ hu,X_neg hn hQ hu,Y,odd_eq _ _ hn hQ (hu.neg (by omega) hQ),
    x_neg,odd_eq _ _ hn hQ hu]
  ring

def m (Q : Point K A C) (n : ℕ) (U V : Point K A C) :=
  slopeSum Q n U+slopeSum Q n V+slopeSum Q n (U+V)

variable (hB : B₁ Q n ≠ 0)

include hn hQ hB in
theorem line (hu : Outside Q U) (hv : Outside Q V) (hs : Outside Q (U+V)) :
    m Q n U V * (X Q n U + X Q n V) = Y Q n U + Y Q n V := by
  by_cases h : Outside Q (U-V)
  · exact (target_slope hn hQ hB ⟨hu,hv,hs,h⟩).2
  · obtain ⟨i,hi⟩ := (not_outside (by omega) hQ).mp h
    have he : U=V+i • Q := by rw [← hi]; abel
    rw [he,X_shift hQ,Y_shift hn hQ hv,CharTwo.add_self_eq_zero,mul_zero,
      CharTwo.add_self_eq_zero]

include hn hQ in
theorem abscissa_add (hu : Outside Q U) (hv : Outside Q V) (hs : Outside Q (U+V)) :
    X Q n (U+V) = (m Q n U V)^2 + m Q n U V + X Q n U + X Q n V + algebraMap k K A := by
  have h₁ := slope_as Q U hn hQ hu
  have h₂ := slope_as Q V hn hQ hv
  have h₃ := slope_as Q (U+V) hn hQ hs
  rw [m,CharTwo.add_sq,CharTwo.add_sq]
  grind

include hn hQ hB in
theorem ordinate_add (hu : Outside Q U) (hv : Outside Q V) (hs : Outside Q (U+V)) :
    Y Q n (U+V) = Y Q n U + m Q n U V * (X Q n U+X Q n (U+V)) + X Q n (U+V) := by
  have hh : U+(-(U+V))= -V := by abel
  have he : Outside Q (U+(-(U+V))) := by rw [hh]; exact hv.neg (by omega) hQ
  have h := line hn hQ hB hu (hs.neg (by omega) hQ) he
  have hm : m Q n U (-(U+V)) = m Q n U V := by
    rw [m,m,hh,slope_neg hn hQ hs,slope_neg hn hQ hv]
    grind
  rw [X_neg hn hQ hs,Y_neg hn hQ hs,hm] at h
  grind

end BinaryHecke.TargetLaw
