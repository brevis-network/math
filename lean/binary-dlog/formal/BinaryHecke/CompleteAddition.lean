import BinaryHecke.KernelOutside

/-!
# Extending distinct-coset addition to every pair

For a map invariant under a cyclic kernel, additivity on cosets distinct
up to sign suffices given the negation law and two auxiliary cosets.
A Lang point whose translation has order at least five supplies the two
auxiliary cosets uniformly.
-/

namespace BinaryHecke.CompleteAddition

open BinaryHecke.KernelOutside

variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
  {d : ℕ} {Q P U V : E} {π : E →+ E}
  (hd : 5 ≤ d) (hQ : addOrderOf Q=d) (hfix : π Q=Q) (hlang : π P=P+Q)

include hQ hfix hlang in
theorem marked (j : ℕ) (hj : 0 < j) (hj' : j < d) : Outside Q (j • P) := by
  intro i hi
  have he := congrArg π hi
  rw [map_add,map_nsmul,map_nsmul,hfix,hlang,nsmul_add,add_right_comm,hi,zero_add,
    map_zero] at he
  have hh := addOrderOf_dvd_of_nsmul_eq_zero he
  rw [hQ] at hh
  exact hj'.not_ge (Nat.le_of_dvd hj hh)

include hd hQ in
theorem separate (h : ¬ Outside Q U) (h₁ : Outside Q (U-V)) : Outside Q V := by
  by_contra hv
  obtain ⟨i,hi⟩ := (not_outside (by omega) hQ).mp h
  obtain ⟨j,hj⟩ := (not_outside (by omega) hQ).mp hv
  obtain ⟨k,hk⟩ := neg_multiple (by omega) hQ j
  exact (not_outside (by omega) hQ).mpr ⟨i+k,by rw [hi,hj,sub_eq_add_neg,hk,add_nsmul]⟩ h₁

include hd hQ hfix hlang in
theorem auxiliary (hu : Outside Q U) :
    ∃ W, Apart Q U W ∧ Outside Q (W+W) := by
  have h1 : Outside Q P := by simpa using marked hQ hfix hlang 1 (by decide) (by omega)
  have h2 : Outside Q (P+P) := by
    simpa only [two_nsmul] using marked hQ hfix hlang 2 (by decide) (by omega)
  have h3 : Outside Q (P+P+P) := by
    rw [← two_nsmul,← succ_nsmul]
    exact marked hQ hfix hlang _ (by decide) (by omega)
  have h4 : Outside Q (P+P+(P+P)) := by
    rw [← two_nsmul,← two_nsmul,← mul_nsmul]
    exact marked hQ hfix hlang _ (by decide) (by omega)
  by_cases ht : Outside Q (U+P) ∧ Outside Q (U-P)
  · exact ⟨P,⟨hu,h1,ht.1,ht.2⟩,h2⟩
  refine ⟨P+P,⟨hu,h2,?_,?_⟩,h4⟩
  · by_contra hh
    apply ht
    exact ⟨separate hd hQ hh (by rw [show U+(P+P)-(U+P)=P by abel]; exact h1),
      separate hd hQ hh (by rw [show U+(P+P)-(U-P)=P+P+P by abel]; exact h3)⟩
  · by_contra hh
    apply ht
    exact ⟨separate hd hQ hh (by rw [show U-(P+P)-(U+P)=-(P+P+P) by abel]; exact h3.neg (by omega) hQ),
      separate hd hQ hh (by rw [show U-(P+P)-(U-P)= -P by abel]; exact h1.neg (by omega) hQ)⟩

variable (f : E → E') (fz : ∀ Z, ¬ Outside Q Z → f Z = 0)
  (fs : ∀ Z (i : ℕ), f (Z+i • Q) = f Z)
  (fn : ∀ Z, Outside Q Z → f (-Z)= -f Z)
  (fa : ∀ Z W, Apart Q Z W → f (Z+W)=f Z+f W)

include hd hQ hfix hlang fn fa in
theorem double (hu : Outside Q U) (h₂ : Outside Q (U+U)) : f (U+U)=f U+f U := by
  obtain ⟨W,hw,hww⟩ := auxiliary hd hQ hfix hlang hu
  have hw' : Apart Q U (-W) := ⟨hu,hw.right.neg (by omega) hQ,
    by rw [← sub_eq_add_neg]; exact hw.minus,by rw [sub_neg_eq_add]; exact hw.plus⟩
  have hh : Apart Q (U+W) (U-W) :=
    ⟨hw.plus,hw.minus,by rw [show U+W+(U-W)=U+U by abel]; exact h₂,
      by rw [show U+W-(U-W)=W+W by abel]; exact hww⟩
  rw [show U+U=U+W+(U-W) by abel,fa _ _ hh,fa _ _ hw,sub_eq_add_neg,fa _ _ hw',
    fn _ hw.right]
  abel

include hd hQ hfix hlang fz fs fn fa in
theorem add (U V : E) : f (U+V)=f U+f V := by
  by_cases hu : Outside Q U
  · by_cases hv : Outside Q V
    · by_cases hp : Outside Q (U+V)
      · by_cases hm : Outside Q (V-U)
        · exact fa _ _ ⟨hu,hv,hp,by rw [← neg_sub]; exact hm.neg (by omega) hQ⟩
        · obtain ⟨i,hi⟩ := (not_outside (by omega) hQ).mp hm
          have he : V=U+i • Q := by rw [← hi]; abel
          have h₂ : Outside Q (U+U) := by
            rw [he,← add_assoc] at hp
            simpa using hp.minus (by omega) hQ i
          rw [he,← add_assoc,fs,fs,double hd hQ hfix hlang f fn fa hu h₂]
      · obtain ⟨i,hi⟩ := (not_outside (by omega) hQ).mp hp
        have he : V= -U+i • Q := by rw [← hi]; abel
        rw [fz _ hp,he,fs,fn _ hu,add_neg_cancel]
    · obtain ⟨i,hi⟩ := (not_outside (by omega) hQ).mp hv
      rw [fz _ hv,hi,fs,add_zero]
  · obtain ⟨i,hi⟩ := (not_outside (by omega) hQ).mp hu
    rw [fz _ hu,hi,add_comm (i • Q),fs,zero_add]

end BinaryHecke.CompleteAddition
