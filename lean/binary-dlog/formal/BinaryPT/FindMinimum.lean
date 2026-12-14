import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range

namespace BinaryPT

open Finset

/-- Scanning the initial segment in increasing order realizes a finite minimum. -/
theorem find_minimum (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (List.range m).find? (fun j => decide (p j)) =
    let good := (range m).filter p
    if h : good.Nonempty then some (good.min' h) else none := by
  let good := (range m).filter p
  by_cases h : good.Nonempty
  · change _ = if h' : good.Nonempty then some (good.min' h') else none
    rw [dif_pos h]
    obtain ⟨hlt,hp⟩ := mem_filter.mp (good.min'_mem h)
    refine List.find?_eq_some_iff_getElem.mpr ⟨decide_eq_true hp,good.min' h,?_,?_,?_⟩
    · simpa only [List.length_range] using mem_range.mp hlt
    · exact List.getElem_range _
    · intro j hj
      have hj' : ¬p j := fun hh => (not_le_of_gt hj)
        (good.min'_le j (mem_filter.mpr ⟨mem_range.mpr (hj.trans (mem_range.mp hlt)),hh⟩))
      simp [hj']
  · change _ = if h' : good.Nonempty then some (good.min' h') else none
    rw [dif_neg h]
    apply List.find?_eq_none.mpr
    intro j hj
    have hm : ¬p j := fun hj' => h ⟨j,mem_filter.mpr ⟨mem_range.mpr (List.mem_range.mp hj),hj'⟩⟩
    simp [hm]

end BinaryPT
