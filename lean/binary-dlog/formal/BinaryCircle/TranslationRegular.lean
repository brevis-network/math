import BinaryCircle.ShiftRegular
import BinaryCircle.JetOrdinate
import BinaryCircle.CoverOnto

/-!
# Regular values under translation

Sending the two coordinate functions to their prescribed regular values
suffices to pull back any local fraction. For translation on the binary
model, two secants through an intermediate point handle every pair of
affine endpoints. This also covers the tangent case.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open BinaryHecke.Model Plane.Local
open WeierstrassCurve.Affine (CoordinateRing)
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C : k}

section Pullback

variable {W : WeierstrassCurve.Affine L}

theorem Regular.power {P : W.Point} {hp : P ≠ 0} {f : W.FunctionField} {a : L}
    (h : Regular (ev P hp) f a) (n : ℕ) :
    Regular (ev P hp) (f^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using regular_coeff hp 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

local notation "V" => ((curve A C)⁄L)

theorem pullback_regular {P : W.Point} {Q : Point L A C} (hp : P ≠ 0) (hq : Q ≠ 0)
    (σ : (V).FunctionField →+* W.FunctionField)
    (hs : ∀ a : L, σ (coefficient V a) = coefficient W a)
    (hx : Regular (ev P hp) (σ (fieldX V)) (x Q))
    (hy : Regular (ev P hp) (σ (fieldY V)) (y Q))
    {f : (V).FunctionField} {a : L} (h : Regular (ev Q hq) f a) :
    Regular (ev P hp) (σ f) a := by
  let i := algebraMap (V).CoordinateRing (V).FunctionField
  have hr (b : (V).CoordinateRing) : Regular (ev P hp) (σ (i b)) (ev Q hq b) := by
    have hx' : Regular (ev P hp) (σ (i (CoordinateRing.mk V (Polynomial.C Polynomial.X))))
        (ev Q hq (CoordinateRing.mk V (Polynomial.C Polynomial.X))) := by
      rw [show CoordinateRing.mk V (Polynomial.C Polynomial.X) = CoordinateRing.XClass V 0
        by simp [CoordinateRing.XClass]]
      cases Q with
      | zero => exact (hq rfl).elim
      | some z w hQ => rw [ev_X, sub_zero]; exact hx
    have hy' : Regular (ev P hp) (σ (i (CoordinateRing.mk V Polynomial.X)))
        (ev Q hq (CoordinateRing.mk V Polynomial.X)) := by
      rw [show CoordinateRing.mk V Polynomial.X = CoordinateRing.YClass V (Polynomial.C 0)
        by simp [CoordinateRing.YClass]]
      cases Q with
      | zero => exact (hq rfl).elim
      | some z w hQ => rw [ev_Y]; exact hy
    have hc (t : L) : Regular (ev P hp) (σ (i (CoordinateRing.mk V (Polynomial.C (Polynomial.C t)))))
        (ev Q hq (CoordinateRing.mk V (Polynomial.C (Polynomial.C t)))) := by
      change Regular _ (σ (coefficient V t)) (ev Q hq (algebraMap L (V).CoordinateRing t))
      rw [hs, ev_scalar]
      exact regular_coeff hp t
    have hpoly (p : Polynomial L) : Regular (ev P hp) (σ (i (CoordinateRing.mk V (Polynomial.C p))))
        (ev Q hq (CoordinateRing.mk V (Polynomial.C p))) := by
      induction p using Polynomial.induction_on' with
      | add p r ih ik =>
        simp only [map_add]
        exact ih.add ik
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow]
        exact (hc c).mul (hx'.power n)
    obtain ⟨p,r,rfl⟩ := CoordinateRing.exists_smul_basis_eq b
    simp only [CoordinateRing.smul, mul_one, map_add, map_mul]
    exact (hpoly p).add ((hpoly r).mul hy')
  obtain ⟨u,v,hv,he,hu⟩ := h
  have hm := (hr u).div (hr v) hv
  change i u = f * i v at he
  rw [he, map_mul, mul_div_cancel_right₀ _ ((hr v).ne_zero hv), hu, mul_div_cancel_right₀ _ hv] at hm
  exact hm

end Pullback

variable [DecidableEq L] [CharP L 2]

theorem double_fiber_finite (V : Point L A C) : {U : Point L A C | 2 • U = V}.Finite := by
  have hzero : {U : Point L A C | 2 • U = 0}.Finite := by
    by_cases h : ∃ T : Point L A C, T ≠ 0 ∧ 2 • T = 0
    · obtain ⟨T,ht,hT⟩ := h
      refine ((Set.finite_singleton (-T)).insert T |>.insert 0).subset ?_
      intro U hu
      by_cases he : U = 0
      · exact Set.mem_insert_iff.mpr (.inl he)
      have hx := ((x_eq_zero_iff U).mpr hu).trans ((x_eq_zero_iff T).mpr hT).symm
      exact Set.mem_insert_iff.mpr (.inr (Set.mem_insert_iff.mpr (pair U T he ht hx)))
    · exact (Set.finite_singleton 0).subset fun U hu => by
        change U = 0
        exact by_contra fun he => h ⟨U,he,hu⟩
  by_cases h : ∃ R : Point L A C, 2 • R = V
  · obtain ⟨R,rfl⟩ := h
    apply (hzero.image (· + R)).subset
    intro U hu
    refine ⟨U-R, ?_, sub_add_cancel _ _⟩
    change 2 • (U-R) = 0
    rw [smul_sub, sub_eq_zero]
    exact hu
  · exact Set.finite_empty.subset fun U hu => (h ⟨U,hu⟩).elim

omit [DecidableEq L] [CharP L 2] in
theorem infinite_points [CharP k 2] [IsAlgClosed L] (A : k) (hc : C ≠ 0) :
    Infinite (Point L A C) := by
  apply Infinite.of_surjective (x (A := A) (C := C) (K := L))
  intro z
  obtain ⟨w,hw⟩ := ordinate (algebraMap k L A) (algebraMap k L C) z
  obtain ⟨P,_,hx,_⟩ := realize hc z w hw
  exact ⟨P,hx⟩

theorem secant_intermediate [CharP k 2] [IsAlgClosed L] (hc : C ≠ 0)
    (P V : Point L A C) (hp : P ≠ 0) (hv : V ≠ 0) :
    ∃ U : Point L A C, U ≠ 0 ∧ U-P ≠ 0 ∧ V-U ≠ 0 ∧
      x P + x (U-P) ≠ 0 ∧ x U + x (V-U) ≠ 0 := by
  let _ := infinite_points (L := L) A hc
  obtain ⟨U,hu⟩ := ((double_fiber_finite V).insert (P+P)
    |>.insert P |>.insert V |>.insert 0).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨hu,hv',hp',hd,hu'⟩ := hu
  have h₁ := sub_ne_zero.mpr hp'
  have h₂ := sub_ne_zero.mpr (Ne.symm hv')
  refine ⟨U,hu,h₁,h₂,?_,?_⟩
  · intro hz
    rcases pair _ _ hp h₁ (CharTwo.add_eq_zero.mp hz) with he|he
    · exact hd (eq_sub_iff_add_eq.mp he).symm
    · rw [neg_sub, eq_sub_iff_add_eq] at he
      exact hu (add_left_cancel (he.trans (add_zero P).symm))
  · intro hz
    rcases pair _ _ hu h₂ (CharTwo.add_eq_zero.mp hz) with he|he
    · exact hu' ((two_nsmul U).trans (eq_sub_iff_add_eq.mp he))
    · rw [neg_sub, eq_sub_iff_add_eq] at he
      exact hv (add_left_cancel (he.trans (add_zero U).symm))

variable (hc : C ≠ 0) (τ : Point L A C → ((curve A C)⁄L).FunctionField →+* ((curve A C)⁄L).FunctionField)
    (law : ∀ Q R f, τ Q (τ R f) = τ (Q+R) f)
    (const : ∀ Q a, τ Q (coefficient ((curve A C)⁄L) a) = coefficient ((curve A C)⁄L) a)
    (Xform : ∀ Q, Q ≠ 0 → τ Q (fieldX ((curve A C)⁄L)) =
      let W := (curve A C)⁄L
      let r := (fieldY W + coefficient W (y Q)) / (fieldX W + coefficient W (x Q))
      r^2 + r + fieldX W + coefficient W (x Q) + coefficient W (algebraMap k L A))
    (Yform : ∀ Q, Q ≠ 0 → τ Q (fieldY ((curve A C)⁄L)) =
      let W := (curve A C)⁄L
      let r := (fieldY W + coefficient W (y Q)) / (fieldX W + coefficient W (x Q))
      fieldY W + τ Q (fieldX W) + r * (τ Q (fieldX W) + fieldX W))

include const Xform Yform in
theorem translation_secant (P Q : Point L A C) (hp : P ≠ 0) (hp' : P+Q ≠ 0)
    (hq : Q ≠ 0) (hn : x P + x Q ≠ 0) (f : ((curve A C)⁄L).FunctionField) (a : L)
    (hf : Regular (ev (P+Q) hp') f a) : Regular (ev P hp) (τ Q f) a := by
  have hr := ((fieldY_regular hp).add (regular_coeff hp (y Q))).div
    ((fieldX_regular hp).add (regular_coeff hp (x Q))) hn
  have hx : Regular (ev P hp) (τ Q (fieldX ((curve A C)⁄L))) (x (P+Q)) := by
    rw [Xform Q hq, (secant P Q hp hq hn).2]
    exact ((((hr.power 2).add hr).add (fieldX_regular hp)).add
      (regular_coeff hp (x Q))).add (regular_coeff hp (algebraMap k L A))
  have hy : Regular (ev P hp) (τ Q (fieldY ((curve A C)⁄L))) (y (P+Q)) := by
    rw [Yform Q hq, secant_y P Q hp hq hn]
    exact ((fieldY_regular hp).add hx).add (hr.mul (hx.add (fieldX_regular hp)))
  exact pullback_regular hp hp' (τ Q) (const Q) hx hy hf

include hc law const Xform Yform in
theorem translation_regular [CharP k 2] [IsAlgClosed L]
    (P Q : Point L A C) (hp : P ≠ 0) (hp' : P+Q ≠ 0) (f : ((curve A C)⁄L).FunctionField) (a : L)
    (hf : Regular (ev (P+Q) hp') f a) : Regular (ev P hp) (τ Q f) a := by
  obtain ⟨U,hu,h₁,h₂,hx,hy⟩ := secant_intermediate hc P (P+Q) hp hp'
  have h₃ : U+(P+Q-U) ≠ 0 := by rw [add_sub_cancel]; exact hp'
  have h₄ : P+(U-P) ≠ 0 := by rw [add_sub_cancel]; exact hu
  have hv : Regular (ev U hu) (τ (P+Q-U) f) a := by
    apply translation_secant τ const Xform Yform U _ hu h₃ h₂ hy
    simpa only [add_sub_cancel] using hf
  have hz := translation_secant τ const Xform Yform P _ hp h₄ h₁ hx
    (τ (P+Q-U) f) a (by simpa only [add_sub_cancel] using hv)
  rw [law, show U-P+(P+Q-U) = Q by abel] at hz
  exact hz

end BinaryCircle.Weight.Divisors.Weierstrass
