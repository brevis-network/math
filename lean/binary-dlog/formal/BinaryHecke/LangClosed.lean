import BinaryHecke.CofiniteRatio
import BinaryHecke.Model

/-!
# The Lang map on the ordinary curve

Over an algebraically closed field, every abscissa has an ordinate.
Write u = (y + C)/x. Then u² + u = x + C/x + A, so u^q + u is a
trace polynomial in x + C/x + A. This eliminates the ordinate from
the secant formula for π(P) - P. The resulting rational function has
finite fibres since the kernel consists of base-field points.
-/

namespace BinaryHecke.Model

open Polynomial Filter

variable {K : Type*} [Field K]

/-- Every abscissa of an ordinary curve lifts over an algebraically closed field. -/
theorem ordinate [IsAlgClosed K] (a c z : K) :
    ∃ w : K, Kloosterman.eqn a c z w := by
  let p : K[X] := X^2 + C z * X - C (z^3 + a*z^2 + c^2)
  have hdeg : p.degree ≠ 0 := by
    intro h
    have hh := congrArg (fun b : K[X] => b.coeff 2) (eq_C_of_degree_le_zero h.le)
    simp only [p,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,
      coeff_C_of_ne_zero (by decide : (2:ℕ) ≠ 0)] at hh
    norm_num at hh
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨w,by simpa [p,IsRoot,Kloosterman.eqn,sub_eq_zero] using hw⟩

namespace Lang

/-- Cleared trace numerator, multiplied by x^q. -/
noncomputable def traceNum (m : ℕ) (a c : K) : K[X] :=
  ∑ i ∈ Finset.range m, X^(2^m-2^i) * (X^2 + C c + C a * X)^(2^i)

noncomputable def den (m : ℕ) : K[X] :=
  X * (X^(2^m) + X)^2

noncomputable def num (m : ℕ) (a c : K) : K[X] :=
  let v := traceNum m a c + X
  let w : K[X] := X^(2^m) + X
  (C c + X * X^(2^m)) * w^2 + X * v^2 + X * v * w

variable [CharP K 2]

theorem den_ne {m : ℕ} (hm : 1 < 2^m) : (den m : K[X]) ≠ 0 := by
  have h := FiniteField.X_pow_card_sub_X_ne_zero K hm
  rw [CharTwo.sub_eq_add] at h
  exact mul_ne_zero X_ne_zero (pow_ne_zero _ h)

theorem traceNum_eval (m : ℕ) {a c z u : K} (hz : z ≠ 0)
    (hu : u^2 + u = z + c/z + a) :
    eval z (traceNum m a c) = z^(2^m) * (u^(2^m)+u) := by
  have hm : z^2 + c + a*z = z * (u^2+u) := by
    rw [hu]
    field_simp
  rw [traceNum,eval_finsetSum,← Orbit.tr_sq_add,Orbit.tr,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : 2^i ≤ 2^m := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi).le
  simp only [eval_mul,eval_pow,eval_X,eval_add,eval_C,hm,mul_pow]
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hi']

theorem ratio (m : ℕ) {a c z w : K} (hz : z ≠ 0)
    (hc : c^(2^m)=c) (hw : Kloosterman.eqn a c z w)
    (hd : z^(2^m)+z ≠ 0) :
    let r := (w^(2^m)+(w+z))/(z^(2^m)+z)
    r^2 + r + z^(2^m) + z + a = eval z (num m a c) / eval z (den m) := by
  let u := (w+c)/z
  let v := eval z (traceNum m a c) + z
  let b := z^(2^m)+z
  have hu : u^2 + u = z+c/z+a := EvenCoordinates.complete_square hz hw
  have hw' : w = z * u + c := by
    unfold u
    rw [mul_div_cancel₀ _ hz,CharTwo.add_cancel_right]
  have hr : (w^(2^m)+(w+z))/(z^(2^m)+z) = u + v/b := by
    change _ / b = _
    rw [div_eq_iff hd,add_mul,div_mul_cancel₀ _ hd]
    unfold v
    rw [traceNum_eval m hz hu,hw',add_pow_char_pow,mul_pow,hc]
    grind
  dsimp only
  rw [hr,CharTwo.add_sq]
  have hnum : eval z (num m a c) = (c + z*z^(2^m))*b^2 + z*v^2 + z*v*b := by
    simp [num,v,b]
  have hden : eval z (den m) = z*b^2 := by simp [den,b]
  rw [hnum,hden]
  calc
    _ = (u^2+u) + (v/b)^2 + v/b + z^(2^m) + z + a := by ring
    _ = c/z + (v/b)^2 + v/b + z^(2^m) := by rw [hu]; grind
    _ = _ := by
      have hb : b ≠ 0 := hd
      field_simp
      ring

end Lang

variable {k : Type*} [Field k] [Fintype k] [CharP k 2] [CharP K 2]
  [Algebra k K] [DecidableEq K] {A C : k}

omit [CharP K 2] in
theorem fixed_finite (A : k) (hc : C ≠ 0) :
    {P : Point K A C | π K A C P = P}.Finite := by
  classical
  have hp : 0 < Nat.card {P : Point K A C // π K A C P = P} := by
    rw [card_fixed A hc,Kloosterman.count]
    exact Nat.succ_pos _
  exact Set.finite_coe_iff.mp (Nat.card_pos_iff.mp hp).2

/-- Surjectivity of the Lang map, proved here for the ordinary model. -/
theorem lang_surjective [IsAlgClosed K] (A : k) (hc : C ≠ 0) :
    Function.Surjective (π K A C - AddMonoidHom.id (Point K A C)) := by
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  let a := algebraMap k K A
  let c := algebraMap k K C
  have hmc : c^(2^m.val)=c := by
    unfold c
    rw [← hm, ← map_pow,FiniteField.pow_card]
  have hm' : 1 < 2^m.val := hm ▸ Fintype.one_lt_card
  have hker : {P : Point K A C | (π K A C - AddMonoidHom.id (Point K A C)) P = 0}.Finite := by
    simpa only [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero] using
      (fixed_finite (K:=K) A hc)
  apply CofiniteRatio.surjective x _ pair hker (Lang.num m.val a c) (Lang.den m.val)
    (Lang.den_ne hm')
  filter_upwards [CofiniteRatio.eventually_ne_zero (Lang.den_ne (K:=K) hm')] with z hz
  simp only [Lang.den,eval_mul,eval_pow,eval_add,eval_X,mul_ne_zero_iff,pow_ne_zero_iff
    (by decide : (2:ℕ) ≠ 0)] at hz
  obtain ⟨w,hw⟩ := ordinate a c z
  obtain ⟨P,hp,hx,hy⟩ := realize (A:=A) hc z w hw
  refine ⟨P,hx,?_,?_⟩
  · rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_ne_zero]
    intro he
    have h := x_frob P
    rw [he,hx,hm] at h
    exact hz.2 (CharTwo.add_eq_zero.mpr h.symm)
  · have hne : x (π K A C P) + x (-P) ≠ 0 := by
      rw [x_neg,x_frob,hx,hm]
      exact hz.2
    have hp' : π K A C P ≠ 0 := by
      intro h
      have h' := x_frob P
      rw [h,hx] at h'
      exact (pow_ne_zero _ hz.1) h'.symm
    have hs := (secant _ _ hp' (neg_ne_zero.mpr hp) hne).2
    rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_add_neg,hs,
      x_neg,y_neg,x_frob,y_frob,hx,hy,hm]
    exact Lang.ratio m.val hz.1 hmc hw hz.2

end BinaryHecke.Model
