import BinaryHecke.LangClosed
import BinaryHecke.KummerLaw

/-!
# Surjectivity of the Lang map on the twist

The ordinary Lang map already has a rational expression in the
abscissa. The sum and difference formula for the two abscissae changes
the numerator by one monomial. The kernel of the new map is finite
because its abscissae are in the base field.
-/

namespace BinaryHecke.AntiLang

open BinaryHecke.Model Polynomial Filter

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP k 2] [CharP K 2] [IsAlgClosed K] {A C : k}

omit [CharP K 2] in
theorem anti_finite (A : k) (hc : C ≠ 0) :
    {P : Point K A C | π K A C P= -P}.Finite := by
  have hl (t : k) : ∃ U : Point K A C, U ≠ 0 ∧ x U=algebraMap k K t := by
    obtain ⟨w,hw⟩ := Model.ordinate (algebraMap k K A) (algebraMap k K C) (algebraMap k K t)
    obtain ⟨U,hu,hx,_⟩ := Model.realize (A:=A) hc _ w hw
    exact ⟨U,hu,hx⟩
  choose U hu hx using hl
  have hs := ((Set.finite_range U).union (Set.finite_range (fun t => -U t))).insert 0
  apply hs.subset
  intro P hp
  change π K A C P= -P at hp
  by_cases h : P=0
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  have ht : x P ^ Fintype.card k = x P := by rw [← x_frob,hp,x_neg]
  obtain ⟨t,he⟩ := Kloosterman.preimage (algebraMap k K) rfl ht
  apply Set.mem_insert_of_mem
  rcases Model.pair P _ h (hu t) (he.symm.trans (hx t).symm) with h'|h'
  · exact Or.inl ⟨t,h'.symm⟩
  · exact Or.inr ⟨t,h'.symm⟩

omit [Fintype k] [DecidableEq K] [IsAlgClosed K] in
private theorem ratio_sum (m : ℕ) {z a c w v : K}
    (hz : z ≠ 0) (hc : c^(2^m)=c) (hw : Kloosterman.eqn a c z w)
    (hd : z^(2^m)+z ≠ 0)
    (hv : let r := (w^(2^m)+(w+z))/(z^(2^m)+z)
          v+(r^2+r+z^(2^m)+z+a)=z^(2^m)*z/(z^(2^m)+z)^2) :
    v = eval z (Lang.num m a c + X^(2^m+2)) / eval z (Lang.den m) := by
  change v+_= _ at hv
  rw [Lang.ratio m hz hc hw hd] at hv
  rw [eval_add,eval_pow,eval_X,add_div]
  have he : z^(2^m+2) / eval z (Lang.den m) = z^(2^m)*z/(z^(2^m)+z)^2 := by
    rw [Lang.den,eval_mul,eval_X,eval_pow,eval_add,eval_pow,eval_X,pow_add]
    field_simp
  rw [he,← hv]
  grind

theorem surjective (A : k) (hc : C ≠ 0) :
    Function.Surjective (π K A C + AddMonoidHom.id (Point K A C)) := by
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  let a := algebraMap k K A
  let c := algebraMap k K C
  have hmc : c^(2^m.val)=c := by
    unfold c
    rw [← hm,← map_pow,FiniteField.pow_card]
  have hm' : 1 < 2^m.val := hm ▸ Fintype.one_lt_card
  have hker : {P : Point K A C | (π K A C + AddMonoidHom.id (Point K A C)) P = 0}.Finite := by
    simpa only [AddMonoidHom.add_apply,AddMonoidHom.id_apply,add_eq_zero_iff_eq_neg] using
      anti_finite (K:=K) A hc
  apply CofiniteRatio.surjective x _ Model.pair hker
    (Lang.num m.val a c + X^(2^m.val+2)) (Lang.den m.val) (Lang.den_ne hm')
  filter_upwards [CofiniteRatio.eventually_ne_zero (Lang.den_ne (K:=K) hm')] with z hz
  simp only [Lang.den,eval_mul,eval_pow,eval_add,eval_X,mul_ne_zero_iff,pow_ne_zero_iff
    (by decide : (2:ℕ) ≠ 0)] at hz
  obtain ⟨w,hw⟩ := Model.ordinate a c z
  obtain ⟨P,hp,hx,hy⟩ := Model.realize (A:=A) hc z w hw
  have hne : x (π K A C P)+x P ≠ 0 := by rw [x_frob,hx,hm]; exact hz.2
  have hp' : π K A C P ≠ 0 := by
    intro h
    have h' := x_frob P
    rw [h,hx] at h'
    exact (pow_ne_zero _ hz.1) h'.symm
  refine ⟨P,hx,?_,?_⟩
  · intro h
    rw [AddMonoidHom.add_apply,AddMonoidHom.id_apply,add_eq_zero_iff_eq_neg] at h
    exact hne (by rw [h,x_neg,CharTwo.add_self_eq_zero])
  · rw [AddMonoidHom.add_apply,AddMonoidHom.id_apply]
    have hs := (secant _ _ hp' (neg_ne_zero.mpr hp) (by rw [x_neg]; exact hne)).2
    have hh := sum_diff _ _ hp' hp hne
    rw [sub_eq_add_neg,hs,x_neg,y_neg,x_frob,y_frob,hx,hy,hm] at hh
    exact ratio_sum m.val hz.1 hmc hw hz.2 hh

end BinaryHecke.AntiLang
