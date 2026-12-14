import BinaryCircle.FourVertical

/-!
# A degree-four section through four points with zero sum

The proof uses the addition law on the ordinary binary cubic. In
particular the four points need not be distinct and may include the
origin. The order conditions are the four explicit rows of FourRows.
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}
  [DecidableEq K] [CharP K 2]

private theorem opposite_pairs (P Q R S : Point K A C) (hpq : P+Q=0) (hs : P+Q+R+S=0) :
    Quartic.Has (four P Q R S) := by
  rw [hpq,zero_add] at hs
  rw [add_eq_zero_iff_eq_neg.mp ((add_comm Q P).trans hpq),
      add_eq_zero_iff_eq_neg.mp ((add_comm S R).trans hs)]
  exact Quartic.vertical P R

omit [CharP K 2] in
private theorem other_pair (P Q R S : Point K A C) (hpq : P+Q ≠ 0) (hs : P+Q+R+S=0) :
    R+S ≠ 0 := by
  intro he
  rw [add_assoc (P+Q) R S,he,add_zero] at hs
  exact hpq hs

/-- A nonzero section in the basis `[x²,y,x,1]` with the prescribed
zeros, counting all repetitions by their local coefficients. -/
theorem four_exists (P Q R S : Point K A C) (hs : P+Q+R+S=0) :
    ∃ B : Raw K, B.Nonzero ∧ ∀ T n, n < (four P Q R S).count T →
      hit B (quartic T n) = 0 := by
  change Quartic.Has _
  have hr : P+R+Q+S=0 := by convert hs using 1; abel
  have ht : P+S+Q+R=0 := by convert hs using 1; abel
  by_cases hpq : P+Q=0
  · exact opposite_pairs P Q R S hpq hs
  by_cases hpr : P+R=0
  · rw [show four P Q R S = four P R Q S by
      simp only [four,← Multiset.singleton_add]; ac_rfl]
    exact opposite_pairs P R Q S hpr hr
  by_cases hps : P+S=0
  · rw [show four P Q R S = four P S Q R by
      simp only [four,← Multiset.singleton_add]; ac_rfl]
    exact opposite_pairs P S Q R hps ht
  have hrs := other_pair P Q R S hpq hs
  have hqs := other_pair P R Q S hpr hr
  have hqr := other_pair P S Q R hps ht
  by_cases hp : P=0
  · subst P
    rw [show four 0 Q R S = four Q R S 0 by
      simp only [four,← Multiset.singleton_add]; ac_rfl]
    exact Quartic.origin Q R S (by simpa using hpq) (by simpa using hpr)
      (by simpa using hps) (by simpa using hs)
  by_cases hq : Q=0
  · subst Q
    rw [show four P 0 R S = four P R S 0 by
      simp only [four,← Multiset.singleton_add]; ac_rfl]
    exact Quartic.origin P R S hp (by simpa using hqr) (by simpa using hqs)
      (by simpa using hs)
  by_cases hR : R=0
  · subst R
    rw [show four P Q 0 S = four P Q S 0 by
      simp only [four,← Multiset.singleton_add]; ac_rfl]
    exact Quartic.origin P Q S hp hq (by simpa using hrs) (by simpa using hs)
  by_cases hS : S=0
  · subst S
    exact Quartic.origin P Q R hp hq hR (by simpa using hs)
  exact Quartic.finite P Q R S hp hq hR hS hpq hpr hps hs

end BinaryCircle.Plane
