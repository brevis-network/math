import BinaryHecke.QuotientCoordinates
import BinaryHecke.SecantCocycle

/-!
# Conditions for the secants of translated points

The property outside says that no point of the coset is the origin.
Apart excludes the two coincidences modulo sign. It will only be used
where the corresponding divisions actually occur.
-/

namespace BinaryHecke.KernelOutside

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.SecantCocycle

variable {E : Type*} [AddCommGroup E] {d n : ℕ} {Q U V : E}

def Outside (Q U : E) : Prop := ∀ i : ℕ, U+i • Q ≠ 0

structure Apart (Q U V : E) : Prop where
  left : Outside Q U
  right : Outside Q V
  plus : Outside Q (U+V)
  minus : Outside Q (U-V)

theorem neg_multiple (hd : 0 < d) (hQ : addOrderOf Q = d) (i : ℕ) :
    ∃ j : ℕ, -(i • Q)=j • Q := by
  have hi : i • Q = (i%d) • Q := by
    rw [nsmul_eq_nsmul_iff_modEq,hQ]
    exact (Nat.mod_mod i d).symm
  refine ⟨d-i%d,?_⟩
  rw [eq_comm,← add_eq_zero_iff_eq_neg,hi,← add_nsmul,Nat.sub_add_cancel (Nat.mod_lt _ hd).le,
    ← hQ,addOrderOf_nsmul_eq_zero]

theorem Outside.ne (hu : Outside Q U) : U ≠ 0 := by simpa using hu 0

theorem Outside.shift (hu : Outside Q U) (i : ℕ) : Outside Q (U+i • Q) := by
  intro j
  rw [add_assoc,← add_nsmul]
  exact hu _

theorem Outside.next (hu : Outside Q U) : Outside Q (U+Q) := by simpa using hu.shift 1

theorem Outside.minus (hu : Outside Q U) (hd : 0 < d) (hQ : addOrderOf Q=d) (i : ℕ) :
    Outside Q (U-i • Q) := by
  obtain ⟨j,hj⟩ := neg_multiple hd hQ i
  rw [sub_eq_add_neg,hj]
  exact hu.shift j

theorem Outside.neg (hu : Outside Q U) (hd : 0 < d) (hQ : addOrderOf Q=d) :
    Outside Q (-U) := by
  intro i he
  apply (hu.minus hd hQ i).ne
  rw [← neg_eq_zero,neg_sub,sub_eq_neg_add]
  exact he

theorem not_outside (hd : 0 < d) (hQ : addOrderOf Q=d) :
    ¬ Outside Q U ↔ ∃ i : ℕ, U=i • Q := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hj⟩ := neg_multiple hd hQ i
    exact ⟨j,(add_eq_zero_iff_eq_neg.mp (not_ne_iff.mp hi)).trans hj⟩
  · rintro ⟨i,rfl⟩ hu
    exact (hu.minus hd hQ i).ne (sub_self _)

theorem Apart.swap (h : Apart Q U V) (hd : 0 < d) (hQ : addOrderOf Q=d) : Apart Q V U where
  left := h.right
  right := h.left
  plus := by rw [add_comm]; exact h.plus
  minus := by rw [← neg_sub]; exact h.minus.neg hd hQ

theorem Apart.shift (h : Apart Q U V) (i : ℕ) : Apart Q (U+i • Q) V where
  left := h.left.shift i
  right := h.right
  plus := by rw [add_right_comm]; exact h.plus.shift i
  minus := by rw [add_sub_right_comm]; exact h.minus.shift i

end BinaryHecke.KernelOutside

namespace BinaryHecke.KernelOutside

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.SecantCocycle

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ} {Q U V : Point K A C}

theorem Apart.distinct (h : Apart Q U V) : x U+x V ≠ 0 := by
  intro he
  rcases Model.pair _ _ h.left.ne h.right.ne (CharTwo.add_eq_zero.mp he) with hv|hv
  · exact h.minus.ne (sub_eq_zero.mpr hv)
  · exact h.plus.ne (add_eq_zero_iff_eq_neg.mpr hv)

theorem Outside.denom (hu : Outside Q U) (hQ : addOrderOf Q=2*n)
    {i : ℕ} (hi : 0 < i) (hi' : i < 2*n) : x U+x (i • Q) ≠ 0 :=
  fun he => no_kernel_match Q U hQ hu hi hi' (CharTwo.add_eq_zero.mp he)

theorem Outside.reverse (hu : Outside Q U) (hQ : addOrderOf Q=2*n)
    {i : ℕ} (hi : 0 < i) (hi' : i < 2*n) :
    slope U (i • Q) + slope (U+i • Q) (-(i • Q)) = 1 :=
  SecantCocycle.reverse _ _ hu.ne (multiple_ne Q hQ hi hi')
    (hu.denom hQ hi hi') ((hu.shift i).denom hQ hi hi')

theorem Outside.cocycle (hu : Outside Q U) (hQ : addOrderOf Q=2*n)
    {i j : ℕ} (hi : 0 < i) (hi' : i < 2*n) (hj : 0 < j) (hj' : j < 2*n) :
    slope U (i • Q)+slope (U+i • Q) (j • Q) =
      slope U (j • Q)+slope (U+j • Q) (i • Q) :=
  SecantCocycle.cocycle _ _ _ hu.ne (multiple_ne Q hQ hi hi') (multiple_ne Q hQ hj hj')
    (hu.denom hQ hi hi') (hu.denom hQ hj hj')
    ((hu.shift i).denom hQ hj hj') ((hu.shift j).denom hQ hi hi')

theorem Apart.cocycle (h : Apart Q U V) (hQ : addOrderOf Q=2*n)
    {i : ℕ} (hi : 0 < i) (hi' : i < 2*n) :
    slope U V+slope (U+V) (i • Q) =
      slope U (i • Q)+slope (U+i • Q) V :=
  SecantCocycle.cocycle _ _ _ h.left.ne h.right.ne (multiple_ne Q hQ hi hi')
    h.distinct (h.left.denom hQ hi hi') (h.plus.denom hQ hi hi') (h.shift i).distinct

end BinaryHecke.KernelOutside
