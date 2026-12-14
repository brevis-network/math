import BinaryCircle.Cached
import BinaryPT.Residues

/-!
# Space used by the cached composite-modulus solver

Each combination keeps a prefix of the labels of its first operand. This
bounds the intermediate columns even when the label type admits arbitrarily
large encodings. No completeness or distinctness of the labels is needed.
-/

namespace BinaryPT

open BinaryLog.Linear
open BinaryCircle.Stream

instance instPackStreamColumn {m : ℕ} {C : Type} [Pack C] : Pack (Column m C) :=
  ⟨fun v => encode v.entries⟩

namespace CachedMatrix

variable {m : ℕ} {C R : Type} [Pack C]

/-- Width of the labels alone, including the list spine. -/
def labels (v : Column m C) : ℕ := (encode (v.entries.map Prod.fst)).width

theorem labels_save (cs : List C) (x : Vec m C) :
    labels (save cs x) = (encode cs).width := by
  simp [labels, save, List.map_map, Function.comp_def]

theorem labels_le (v : Column m C) : labels v ≤ (encode v).width := by
  change (encode (v.entries.map Prod.fst)).width ≤ (encode v.entries).width
  induction v.entries with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [List.map_cons, width_encode_cons, width_encode_cons, width_encode_prod a]
    omega

theorem labels_combine (a b : ZMod m) (u v : Column m C) :
    labels (combine a b u v) ≤ labels u := by
  simp only [labels, combine, List.map_zipWith]
  generalize u.entries = xs
  generalize v.entries = ys
  induction xs generalizing ys with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [List.zipWith_nil_right, width_encode_nil, List.map_cons, width_encode_cons]
      omega
    | cons y ys =>
      rw [List.zipWith_cons_cons, List.map_cons, width_encode_cons, width_encode_cons]
      exact Nat.succ_le_succ (Nat.add_le_add_left (ih ys) _)

/-- A residue is at most as wide as the modulus. The number of entries and
each label width are at most the width of the label list. -/
def capacity (m w : ℕ) := w * (w + (encode m).width + 1 + 1) + 1

theorem width_column [NeZero m] {w : ℕ} (v : Column m C) (h : labels v ≤ w) :
    (encode v).width ≤ capacity m w := by
  have hl : v.entries.length ≤ w := by
    simpa only [List.length_map] using
      (length_le_width_encode (v.entries.map Prod.fst)).trans h
  refine (width_encode_list_le v.entries (w := w + (encode m).width + 1) ?_).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ hl))
  intro x hx
  have he : (encode x.1).width ≤ w :=
    (width_encode_of_mem (List.mem_map_of_mem (f := Prod.fst) hx)).trans h
  exact Nat.succ_le_succ (Nat.add_le_add he (width_encode_zmod_le x.2))

theorem small_capacity {I : Type} {X : I → Tree} {m w : I → ℕ}
    (hm : P X m) (hw : Small X w) : Small X (fun i => capacity (m i) (w i)) :=
  (hw.mul (hw.add hm.width).succ.succ).succ

/-- A pivot travels down the list. Every emitted column and the final
pivot inherit their labels from the initial pivot. -/
theorem sweep_shape (row u : Column m C) (vs : List (Column m C)) :
    let t := Cached.sweep row u vs
    labels t.1 ≤ labels u ∧ t.2.length = vs.length ∧ ∀ v ∈ t.2, labels v ≤ labels u := by
  induction vs generalizing u with
  | nil => exact ⟨le_rfl, rfl, by simp [Cached.sweep]⟩
  | cons v vs ih =>
    let p := Cached.pair row u v
    have h₁ : labels p.1 ≤ labels u := labels_combine _ _ _ _
    have h₂ : labels p.2 ≤ labels u := labels_combine _ _ _ _
    obtain ⟨hw, hl, ha⟩ := ih p.1
    exact ⟨hw.trans h₁, congrArg Nat.succ hl, List.forall_mem_cons.mpr
      ⟨h₂, fun x hx => (ha x hx).trans h₁⟩⟩

theorem clear_shape {w : ℕ} (row : Column m C) (vs : List (Column m C))
    (h : ∀ v ∈ vs, labels v ≤ w) :
    (Cached.clear row vs).length = vs.length ∧ ∀ v ∈ Cached.clear row vs, labels v ≤ w := by
  cases vs with
  | nil => exact ⟨rfl, h⟩
  | cons u vs =>
    have hu := h u List.mem_cons_self
    obtain ⟨hw, hl, ha⟩ := sweep_shape row u vs
    refine ⟨congrArg Nat.succ hl, List.forall_mem_cons.mpr ⟨?_, fun x hx => (ha x hx).trans hu⟩⟩
    exact (labels_combine _ _ _ _).trans (hw.trans hu)

theorem process_shape {w : ℕ} (f : R → Vec m C) (cs : List C) (vs : List (Column m C))
    (rs : List R) (h : ∀ v ∈ vs, labels v ≤ w) :
    (Cached.process f cs vs rs).length = vs.length ∧
      ∀ v ∈ Cached.process f cs vs rs, labels v ≤ w := by
  induction rs generalizing vs with
  | nil => exact ⟨rfl, h⟩
  | cons r rs ih =>
    have hs : (Cached.update cs (f r) vs).length = vs.length ∧
        ∀ v ∈ Cached.update cs (f r) vs, labels v ≤ w := by
      simp only [Cached.update]
      split
      · exact clear_shape _ _ h
      · exact ⟨rfl, h⟩
    obtain ⟨hl, ha⟩ := ih _ hs.2
    exact ⟨hl.trans hs.1, ha⟩

theorem width_process [NeZero m] [DecidableEq C] (f : R → Vec m C)
    (cs : List C) (rs : List R) :
    (encode (Cached.process f cs (standard m cs) rs)).width ≤
      cs.length * (capacity m (encode cs).width + 1) + 1 := by
  have hs : ∀ v ∈ standard m cs, labels v ≤ (encode cs).width := by
    intro v hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact (labels_save _ _).le
  obtain ⟨hl, ha⟩ := process_shape f cs _ rs hs
  have he : (Cached.process f cs (standard m cs) rs).length = cs.length :=
    hl.trans (List.length_map _)
  exact (width_encode_list_le _ (fun v hv => width_column v (ha v hv))).trans
    (by rw [he])

section Selection

variable {F O : Type} [Pack F] [Pack O] [DecidableEq F] [DecidableEq O]

theorem pick_shape (cs : List (F ⊕ O)) (xs : List (Column m (F ⊕ O) × O)) :
    (pick cs xs).1 ∣ m ∧ labels (pick cs xs).2 ≤ (encode cs).width := by
  induction xs with
  | nil => exact ⟨dvd_refl _, (labels_save _ _).le⟩
  | cons x xs ih =>
    rcases x with ⟨v, j⟩
    refine ⟨(Nat.gcd_dvd_left _ _).trans ih.1, ?_⟩
    simp only [pick, patch]
    split
    · exact ih.2
    · exact (labels_combine _ _ _ _).trans ih.2

theorem width_pick [NeZero m] (cs : List (F ⊕ O)) (xs : List (Column m (F ⊕ O) × O)) :
    (encode (pick cs xs)).width ≤ (encode m).width + capacity m (encode cs).width + 1 := by
  obtain ⟨hd, hw⟩ := pick_shape cs xs
  have hn := Nat.size_le_size (Nat.le_of_dvd (NeZero.pos m) hd)
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ hn) (width_column _ hw))

end Selection
end CachedMatrix
end BinaryPT
