import BinaryHecke.TargetLaw
import BinaryHecke.CompleteAddition

/-!
# An additive map on the actual Weierstrass groups

The coordinate construction gives a map at all points, with the whole
kernel sent to the origin. The following proof of additivity uses the
complete addition lemma and the explicit secant computation. No theorem
on morphisms of projective curves is needed.
-/

namespace BinaryHecke.AffineQuotient

open BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.ParityKernel
  BinaryHecke.QuotientCoordinates BinaryHecke.TargetLaw BinaryHecke.SlopeFractions
  BinaryHecke.SecantCocycle

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C C₁ : k} {n : ℕ} {Q U V P : Point K A C}

/-- The two affine formulas specify the image completely outside H. -/
structure TraceMap (Q : Point K A C) (n : ℕ) (C₁ : k) where
  f : Point K A C → Point K A C₁
  zero : ∀ U, ¬ Outside Q U → f U=0
  off : ∀ U, Outside Q U → f U ≠ 0 ∧ x (f U)=X Q n U ∧ y (f U)=Y Q n U

omit [CharP K 2] in
theorem exists_map
    (h : ∀ U : Point K A C, (∀ i : ℕ, U+i • Q ≠ 0) →
      ∃ V : Point K A C₁, V ≠ 0 ∧ x V = X Q n U ∧ y V = Y Q n U) :
    Nonempty (TraceMap Q n C₁) := by
  classical
  let f (U : Point K A C) : Point K A C₁ :=
    if hu : Outside Q U then (h U hu).choose else 0
  refine ⟨f,?_,?_⟩
  · intro U hu
    rw [show f U = _ from dif_neg hu]
  · intro U hu
    rw [show f U = _ from dif_pos hu]
    exact (h U hu).choose_spec

omit [CharP K 2] [DecidableEq K] in
theorem point_eq {R S : Point K A C₁} (hr : R ≠ 0) (hs : S ≠ 0)
    (hx : x R=x S) (hy : y R=y S) : R=S := by
  cases R with
  | zero => exact (hr rfl).elim
  | some a b h =>
    cases S with
    | zero => exact (hs rfl).elim
    | some z w g =>
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx,hy⟩

namespace TraceMap

variable (F : TraceMap Q n C₁) (hn : 0 < n) (hQ : addOrderOf Q=2*n)

omit [CharP K 2] in
theorem zero_iff (U : Point K A C) : F.f U=0 ↔ ¬ Outside Q U :=
  ⟨fun he hu => (F.off U hu).1 he, F.zero U⟩

include hn hQ in
omit [CharP K 2] in
theorem kernel (U : Point K A C) : F.f U=0 ↔ ∃ i : ℕ, U=i • Q :=
  (F.zero_iff U).trans (not_outside (by omega) hQ)

include hn hQ in
theorem shift (U : Point K A C) (i : ℕ) : F.f (U+i • Q)=F.f U := by
  by_cases hu : Outside Q U
  · obtain ⟨hp,hx,hy⟩ := F.off U hu
    obtain ⟨hp',hx',hy'⟩ := F.off _ (hu.shift i)
    exact point_eq hp' hp (by rw [hx',hx,X_shift hQ]) (by rw [hy',hy,Y_shift hn hQ hu])
  · have ht : ¬ Outside Q (U+i • Q) := by
      intro h
      apply hu
      simpa using h.minus (by omega) hQ i
    rw [F.zero _ hu,F.zero _ ht]

include hn hQ in
theorem neg (U : Point K A C) (hu : Outside Q U) : F.f (-U)= -F.f U := by
  obtain ⟨hp,hx,hy⟩ := F.off U hu
  obtain ⟨hp',hx',hy'⟩ := F.off _ (hu.neg (by omega) hQ)
  apply point_eq hp' (neg_ne_zero.mpr hp)
  · rw [hx',x_neg,hx,X_neg hn hQ hu]
  · rw [hy',y_neg,hy,hx,Y_neg hn hQ hu]

include hn hQ in
theorem add_apart (hB : B₁ Q n ≠ 0) (U V : Point K A C) (h : Apart Q U V) :
    F.f (U+V)=F.f U+F.f V := by
  obtain ⟨hp,hx,hy⟩ := F.off _ h.left
  obtain ⟨hp',hx',hy'⟩ := F.off _ h.right
  obtain ⟨hs,hxs,hys⟩ := F.off _ h.plus
  have hn' : x (F.f U)+x (F.f V) ≠ 0 := by rw [hx,hx']; exact (target_slope hn hQ hB h).1
  have ha : F.f U+F.f V ≠ 0 := by
    intro he
    apply hn'
    rw [add_eq_zero_iff_eq_neg.mp he,x_neg,CharTwo.add_self_eq_zero]
  have hm : slope (F.f U) (F.f V) = m Q n U V := by
    apply mul_right_cancel₀ hn'
    rw [slope_mul _ _ hn',hx,hx',hy,hy']
    exact (line hn hQ hB h.left h.right h.plus).symm
  have hadd : x (F.f U+F.f V)=X Q n (U+V) := by
    have he : x (F.f U+F.f V) = slope (F.f U) (F.f V)^2 + slope (F.f U) (F.f V) +
        x (F.f U) + x (F.f V) + algebraMap k K A := (secant _ _ hp hp' hn').2
    rw [he,hm,hx,hx',abscissa_add hn hQ h.left h.right h.plus]
  apply point_eq hs ha (hxs.trans hadd.symm)
  rw [hys,ordinate _ _ hp hp' hn',hy,hm,hx,hadd]
  exact ordinate_add hn hQ hB h.left h.right h.plus

variable {π₀ : Point K A C →+ Point K A C} (hd : 5 ≤ 2*n)
  (hfix : π₀ Q=Q) (hlang : π₀ P=P+Q) (hB : B₁ Q n ≠ 0)

include hQ hd hfix hlang hB in
theorem addition (U V : Point K A C) : F.f (U+V)=F.f U+F.f V :=
  CompleteAddition.add hd hQ hfix hlang F.f F.zero (F.shift (by omega) hQ)
    (F.neg (by omega) hQ) (F.add_apart (by omega) hQ hB) U V

/-- The explicit map on point groups as an additive homomorphism. -/
def hom : Point K A C →+ Point K A C₁ where
  toFun := F.f
  map_zero' := F.zero _ (fun h => h.ne rfl)
  map_add' := F.addition hQ hd hfix hlang hB

end TraceMap

end BinaryHecke.AffineQuotient
