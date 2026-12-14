import BinarySecant.DualSlice

/-!
# Detection on the special pencil

Evaluating a translated form on a pair of special directions cuts
the two explicit rulings. The proof uses the fibre equations and
linear algebra, including the cases of a repeated intersection.
-/

namespace BinarySecant.Dual.Chart

variable {G K : Type*} [AddCommGroup G] [Field K] [CharP K 2]
    {C : Chart G K} {F : M K →ₗ[K] M K} {r : G}

private theorem slice_of_sums {l : M K →ₗ[K] K}
    (hl : l ≠ 0) (hA : C.A + C.A ≠ 0) (hp : C.A ≠ r+r) (hm : C.A ≠ -(r+r))
    (hr : 4 • r ≠ 0)
    (p u q v : G) (hpu : p+u = C.b+C.A) (hqv : q+v = C.b-C.A)
    (hpq : p+q = C.b-(r+r)) (huv : u+v = C.b+(r+r))
    (h₁ : l (C.j p) = 0) (h₂ : l (C.j u) = 0)
    (h₃ : l (C.j q) = 0) (h₄ : l (C.j v) = 0)
    (x y : Option K) :
    l (point x y) = 0 ↔ C.u p = x ∨ C.v q = y := by
  have he : C.b+C.A ≠ C.b-C.A := by
    rw [sub_eq_add_neg,ne_eq,add_right_inj,← add_eq_zero_iff_eq_neg]
    exact hA
  have hi : p+q ≠ C.b+C.A := by
    rw [hpq,sub_eq_add_neg,ne_eq,add_right_inj]
    exact hm.symm
  have hj : u+v ≠ C.b+C.A := by
    rw [huv,ne_eq,add_right_inj]
    exact hp.symm
  have hk : p+q ≠ C.b-C.A := by
    rw [hpq,ne_eq,sub_right_inj]
    exact hp.symm
  have hw : u+v ≠ C.b-C.A := by
    rw [huv,sub_eq_add_neg,ne_eq,add_right_inj]
    exact fun h => hm ((congrArg Neg.neg h).trans (neg_neg _)).symm
  have hpn : p ≠ u ∨ q ≠ v := by
    by_cases ht : p=u
    · right
      intro hq
      have hh : p+q = u+v := by rw [ht,hq]
      rw [hpq,huv,sub_eq_add_neg,add_right_inj] at hh
      apply hr
      rw [show (4:ℕ) • r = r+r+(r+r) by abel,add_eq_zero_iff_eq_neg]
      exact hh.symm
    · exact Or.inl ht
  have hqn (h : p = q) : u ≠ v := by
    intro h'
    apply he
    rw [← hpu,← hqv,h,h']
  have ha : C.u p = C.u u := (C.plus _ _).mpr (Or.inr hpu)
  have hb : C.v q = C.v v := (C.minus _ _).mpr (Or.inr hqv)
  rw [j,← ha] at h₂
  rw [j,← hb] at h₄
  refine union_of_rulings (a:=C.u p) (b:=C.v q) hl h₁ h₂ h₃ h₄ ?_ ?_ ?_ x y
  · rw [ne_eq,ne_eq,C.minus,C.plus,hpu,hqv,or_iff_left he,or_iff_left he.symm]
    exact hpn
  · by_cases h : C.v p = C.v q
    · have h' := ((C.minus _ _).mp h).resolve_right hk
      right
      rw [hb,ne_eq,C.minus]
      exact not_or.mpr ⟨hqn h',hw⟩
    · exact Or.inl h
  · by_cases h : C.u q = C.u p
    · have h' := ((C.plus _ _).mp h.symm).resolve_right hi
      right
      intro h''
      exact hqn h' (((C.plus _ _).mp (ha.symm.trans h''.symm)).resolve_right hj)
    · exact Or.inl h

/-- The pullback of the evaluation zero test is the union of the two
indicated affine or projective ruling conditions. -/
theorem Presents.detects (H : C.Presents r F) (hf : Function.Surjective F)
    (hA : C.A + C.A ≠ 0) (hp : C.A ≠ r+r) (hm : C.A ≠ -(r+r))
    (hr : 4 • r ≠ 0) (x y : Option K) (t : G) :
    (raw (F (point x y))).eval (C.h t) (C.h (t-C.A)) = 0 ↔
      C.u (t-r) = x ∨ C.v (C.b-t-r) = y := by
  let l := (linearPair (splitForm (C.h t) (C.h (t-C.A)))).comp F
  have zero (w : G) : l (C.j w) = 0 ↔
      C.h (w+r) = C.h t ∨ C.h (w-r) = C.h (t-C.A) := by
    rw [← H.eval_zero,← pair_eval]
    rfl
  rw [← pair_eval]
  refine slice_of_sums (l:=l) (nonzero_eval F hf _ _) hA hp hm hr
    (t-r) (C.b+C.A-t+r) (C.b-t-r) (t-C.A+r)
    (by abel) (by abel) (by abel) (by abel)
    ((zero _).mpr ?_) ((zero _).mpr ?_) ((zero _).mpr ?_) ((zero _).mpr ?_) x y
  · exact Or.inl (by rw [sub_add_cancel])
  · exact Or.inr ((C.middle _ _).mpr (Or.inr (by abel)))
  · exact Or.inl ((C.middle _ _).mpr (Or.inr (by abel)))
  · exact Or.inr (by rw [add_sub_cancel_right])

end BinarySecant.Dual.Chart

