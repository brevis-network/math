import BinaryCircle.ParameterRep

/-!
# Coefficients, degree, point sum and Frobenius of a separable pullback

The fiber above a point consists of all translates of a chosen lift.
Every geometric point occurs exactly once over its image. A degree-zero
divisor with zero point sum pulls back to one with the same properties
because multiplication by the kernel cardinality kills the ambiguity
in lifting its point sum.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open FreeAbelianGroup

variable {E E₁ : Type*} [AddCommGroup E] [AddCommGroup E₁]
  {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} [Fintype ν.ker]
  (hs : Function.Surjective ν)

theorem pull_coeff (Z : Div π) (U : E₁) :
    coeff U (pullDiv π hs Z) = coeff (ν U) (FreeAbelianGroup.map Subtype.val Z) := by
  classical
  have he : (coeff U).comp (pullDiv π hs) =
      (coeff (ν U)).comp (FreeAbelianGroup.map (Subtype.val : Fourth π → E)) := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,pullDiv,lift_apply_of,map_sum,
      map_of_apply,coeff_point]
    let a := (hs x.val).choose
    have ha : ν a = x.val := (hs x.val).choose_spec
    by_cases hx : ν U = x.val
    · let i : ν.ker := ⟨a-U,by rw [AddMonoidHom.mem_ker,map_sub,ha,hx,sub_self]⟩
      rw [if_pos hx,Finset.sum_eq_single i]
      · rw [coeff_point,if_pos (show U = a-i.val by
          change U = a-(a-U)
          rw [sub_sub_cancel])]
      · intro j _ hj
        apply (notMem_support_iff _ _).mp
        rw [support_of,Finset.mem_singleton]
        intro hh
        apply hj
        apply Subtype.ext
        change j.val = a-U
        rw [hh,show (hs x.val).choose = a from rfl,sub_sub_cancel]
      · simp
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro j _
      apply (notMem_support_iff _ _).mp
      rw [support_of,Finset.mem_singleton]
      intro hh
      apply hx
      rw [hh,map_sub,AddMonoidHom.mem_ker.mp j.property,sub_zero]
      exact ha
  exact DFunLike.congr_fun he Z

theorem pull_degree (Z : Div π) :
    deg₁ E₁ (pullDiv π hs Z) = Fintype.card ν.ker • degree π Z := by
  have he : (deg₁ E₁).comp (pullDiv π hs) = Fintype.card ν.ker • degree π := by
    apply lift_ext
    intro x
    simp only [AddMonoidHom.comp_apply,pullDiv,lift_apply_of,map_sum,deg₁,
      Finset.sum_const,Finset.card_univ,AddMonoidHom.smul_apply,degree]
  exact DFunLike.congr_fun he Z

def liftSum (π : E →+ E) (hs : Function.Surjective ν) : Div π →+ E₁ :=
  lift (fun x : Fourth π => (hs x.val).choose)

omit [Fintype ν.ker] in
theorem liftSum_image (Z : Div π) : ν (liftSum π hs Z) = cls π Z := by
  have he : ν.comp (liftSum π hs) = cls π := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,liftSum,lift_apply_of,cls,lift_apply_of]
    exact (hs x.val).choose_spec
  exact DFunLike.congr_fun he Z

theorem pull_class (Z : Div π) :
    cls₁ E₁ (pullDiv π hs Z) =
      Fintype.card ν.ker • liftSum π hs Z - degree π Z • (∑ i : ν.ker, i.val) := by
  let r := ∑ i : ν.ker, i.val
  let v : ℤ →+ E₁ := ⟨⟨fun n => n • r,zero_smul ℤ _⟩,fun _ _ => add_smul _ _ _⟩
  have he : (cls₁ E₁).comp (pullDiv π hs) =
      Fintype.card ν.ker • liftSum π hs - v.comp (degree π) := by
    apply lift_ext
    intro x
    simp only [AddMonoidHom.comp_apply,pullDiv,lift_apply_of,map_sum,cls₁,id_eq,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,AddMonoidHom.smul_apply,
      AddMonoidHom.sub_apply,liftSum,degree]
    change _ = _ - (1:ℤ) • r
    rw [one_smul]
  exact DFunLike.congr_fun he Z

theorem pull_zero (Z : Div π) (hd : degree π Z = 0) (hc : cls π Z = 0) :
    deg₁ E₁ (pullDiv π hs Z) = 0 ∧ cls₁ E₁ (pullDiv π hs Z) = 0 := by
  refine ⟨by rw [pull_degree hs,hd,smul_zero],?_⟩
  rw [pull_class hs,hd,zero_smul,sub_zero]
  let z : ν.ker := ⟨liftSum π hs Z,AddMonoidHom.mem_ker.mpr ((liftSum_image hs Z).trans hc)⟩
  exact congrArg Subtype.val (card_nsmul_eq_zero (x := z))

theorem pull_fr (Z : Div π) (hν : ∀ U, ν (π₁ U) = π (ν U))
    (hk : ∀ i : ν.ker, π₁ i.val = i.val) :
    Divisors.conjugate π₁ (pullDiv π hs Z) = pullDiv π hs (fr π Z) := by
  have he : (Divisors.conjugate π₁).comp (pullDiv π hs) = (pullDiv π hs).comp (fr π) := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,fr,map_of_apply]
    let a := (hs x.val).choose
    have ha : ν (π₁ a) = (rotate π x).val := (hν a).trans (congrArg π (hs x.val).choose_spec)
    have h := fiber hs π (π₁ a) (by rw [ha]; exact (rotate π x).property)
    rw [ha,pt_of (rotate π x).property] at h
    rw [h,pullDiv,lift_apply_of,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Divisors.conjugate,map_of_apply,map_sub,hk]; rfl
  exact DFunLike.congr_fun he Z

theorem pull_fixed (Z : Div π) (hr : fr π Z = Z)
    (hν : ∀ U, ν (π₁ U) = π (ν U)) (hk : ∀ i : ν.ker, π₁ i.val = i.val) :
    Divisors.conjugate π₁ (pullDiv π hs Z) = pullDiv π hs Z := by
  rw [pull_fr hs Z hν hk,hr]

end BinaryCircle.Weight.Divisors.Weierstrass
