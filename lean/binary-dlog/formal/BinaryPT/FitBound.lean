import BinaryPT.FitColumn

/-!
# Width of every reachable kernel

The elimination updates one column for each old column, saving precisely
one value for each index. Both dimensions therefore stay fixed through
every suffix of the row fold, even when a pivot is missing.
-/

namespace BinaryPT

open BinaryLog.Eliminate BinaryTwo

section Kernel

variable {C K : Type} [Field K] [DecidableEq K] [DecidableEq C] [Fintype C]

theorem cachedRun_foldr (cs : List C) (rs : List (Column C K)) :
    rs.foldr (fun r vs => Cached.step cs r.read vs) (standard K cs) = Cached.run cs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.foldr_cons, ih, Cached.run]

theorem cachedRun_shape (cs : List C) (rs : List (Column C K)) :
    (Cached.run cs rs).length = cs.length ∧
    ∀ v ∈ Cached.run cs rs, v.entries.length = cs.length := by
  induction rs with
  | nil =>
    rw [Cached.run, standard]
    refine ⟨List.length_map _, ?_⟩
    intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    exact List.length_map _
  | cons r rs ih =>
    rw [Cached.run, Cached.step_eq, eliminate]
    refine ⟨(List.length_map _).trans ih.1, ?_⟩
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact List.length_map _

end Kernel

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (C i)] {cs : ∀ i, List (C i)}

theorem PField.cachedRun_width (hK : PField X K) (hcs : P X cs)
    (hc : ∀ i c, c ∈ cs i) :
    ∃ k : ℕ, ∀ i (rs : List (Column (C i) (K i))),
      (encode (Cached.run (cs i) rs)).width ≤ ((X i).width + 2)^k := by
  have hC : Bounded X C := Bounded.of_small hcs.width fun i c => width_encode_of_mem (hc i c)
  obtain ⟨d, hd⟩ := (hC.prod hK.bounded).list hcs.length_small
  obtain ⟨k, hk⟩ := (hcs.length_small.mul ((Small.width X).cap d).succ).succ
  refine ⟨k, fun i rs => ?_⟩
  obtain ⟨hlen, hrow⟩ := cachedRun_shape (cs i) rs
  apply le_trans _ (hk i)
  change _ ≤ (cs i).length * (((X i).width + 2)^d + 1) + 1
  rw [← hlen]
  apply width_encode_list_le
  intro v hv
  exact hd i ⟨v.entries, (hrow v hv).le⟩

end BinaryPT
