import BinaryCircle.FourFiber

/-!
# Total prescribed order of a nonzero quartic section

After projection to the abscissa, the finite part of a prescribed
zero divisor is a submultiset of the roots of its norm. The defect in
degree also bounds the multiplicity at the origin. Orders up to four
are recorded by the rows `quartic`.
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}
  [DecidableEq K] [CharP K 2]

theorem quartic_bound (hc : algebraMap k K C ≠ 0) {B : Raw K} (hB : B.Nonzero)
    (D : Multiset (Point K A C)) (hmax : ∀ P, D.count P ≤ 4)
    (hv : ∀ T j, j < D.count T → hit B (quartic T j) = 0) :
    D.card ≤ 4 := by
  let E := D.filter (fun T => ¬0=T)
  let N := Quartic.norm (algebraMap k K A) (algebraMap k K C) B
  have hE : E ≤ D := Multiset.filter_le _ _
  have hle : E.map x ≤ N.roots := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases hz : z ∈ E.map x
    · obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hz
      rw [Multiset.count_map,Polynomial.count_roots]
      have hF : E.filter (fun T => x P = x T) ≤ D :=
        (Multiset.filter_le _ _).trans hE
      refine Quartic.fiber_bound B hc hB _ (Multiset.mem_filter.mpr ⟨hP,rfl⟩) ?_ ?_ ?_
      · intro T ht
        obtain ⟨hT,he⟩ := Multiset.mem_filter.mp ht
        exact ⟨Ne.symm (Multiset.mem_filter.mp hT).2,he⟩
      · intro T
        exact (Multiset.count_le_of_le T hF).trans (hmax T)
      · intro T j hj
        exact hv T j (hj.trans_le (Multiset.count_le_of_le T hF))
    rw [Multiset.count_eq_zero_of_notMem hz]
    exact Nat.zero_le _
  have hfin := (Multiset.card_le_card hle).trans (Polynomial.card_roots' N)
  rw [Multiset.card_map] at hfin
  have hinf : N.natDegree + D.count 0 ≤ 4 :=
    Quartic.infinity _ _ B (hmax 0) (hv 0)
  have hcard : E.card + D.count 0 = D.card := by
    rw [add_comm,Multiset.count_eq_card_filter_eq,← Multiset.card_add,Multiset.filter_add_not]
  omega

/-- A given degree-four divisor accounts for every zero and every
multiplicity discernible in the four coefficient rows. -/
theorem quartic_exact (hc : algebraMap k K C ≠ 0) {B : Raw K} (hB : B.Nonzero)
    {D : Multiset (Point K A C)} (hd : D.card = 4)
    (hv : ∀ T j, j < D.count T → hit B (quartic T j) = 0)
    (T : Point K A C) (ht : D.count T < 4) :
    hit B (quartic T (D.count T)) ≠ 0 := by
  intro he
  have hmax : ∀ P, (T ::ₘ D).count P ≤ 4 := by
    intro P
    have h := Multiset.count_le_card P D
    rw [Multiset.count_cons]
    split
    · subst P
      omega
    omega
  have h := quartic_bound hc hB (T ::ₘ D) hmax (by
    intro P j hj
    rw [Multiset.count_cons] at hj
    by_cases hh : P=T
    · subst P
      rw [if_pos rfl] at hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
      · exact hv T j hl
      exact he
    rw [if_neg hh,add_zero] at hj
    exact hv P j hj)
  rw [Multiset.card_cons,hd] at h
  omega

end BinaryCircle.Plane
