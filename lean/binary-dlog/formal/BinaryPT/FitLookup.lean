import BinaryPT.Fold

/-!
# First-match lookup on encoded tables

The fold keeps the first value of each suffix at the requested key.
Only the key representation needs to support equality.
-/

namespace BinaryPT

private theorem lookup_eq_foldr {A B : Type} [DecidableEq A] (a : A) (xs : List (A × B)) :
    xs.lookup a = xs.foldr (fun p z => if a = p.1 then Option.some p.2 else z) none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨u,v⟩
    by_cases h : a = u
    · subst u
      simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, h, ih]

theorem P.lookup {I : Type} {X : I → Tree} {A B : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]
    {xs : ∀ i, List (A i × B i)} {a : ∀ i, A i} (hxs : P X xs) (ha : P X a) :
    P X (fun i => (xs i).lookup (a i)) := by
  refine (hxs.foldr_of_width_le (P.none X B)
    (f := fun i p z => if a i = p.1 then Option.some p.2 else z) ?_ ?_).congr
    (fun _ => (lookup_eq_foldr _ _).symm)
  · intro J Y σ hs p z hp hz
    exact ((ha.pull hs).eq hp.fst).ite hp.snd.some hz
  · intro i p z
    split
    · rw [width_encode_some, width_encode_prod]
      omega
    · omega

end BinaryPT
