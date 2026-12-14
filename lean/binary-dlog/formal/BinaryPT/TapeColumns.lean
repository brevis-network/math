import BinaryPT.SemanticsVM
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Aligned binary stacks on one tape

One tape symbol records a bit or a blank for each stack at the same
depth. All stack tops are aligned at the first cell. The first all-blank
column is therefore the exact end of the stored data.
-/

namespace BinaryPT.SingleTape

open StackVM

abbrev Column := Bank (Option Bool)

instance : Inhabited Column := ⟨⟨none, none, none, none, fun _ => none⟩⟩

instance : DecidableEq Column := by
  rintro ⟨a,b,c,d,f⟩ ⟨a',b',c',d',f'⟩
  simp only [Bank.mk.injEq]
  infer_instance

def column (s : Store) (i : ℕ) : Column :=
  ⟨s.main[i]?, s.aux[i]?, s.buffer[i]?, s.marks[i]?, fun j => (s.work j)[i]?⟩

def width (s : Store) : ℕ :=
  max s.main.length (max s.aux.length (max s.buffer.length
    (max s.marks.length (Finset.univ.sup fun j => (s.work j).length))))

def columns (s : Store) : List Column :=
  (List.range (width s)).map (column s)

def embed (b : Bool) : Column := ⟨some b, none, none, none, fun _ => none⟩

theorem embed_injective : Function.Injective embed := by
  intro a b h
  exact Option.some.inj (congrArg Bank.main h)

@[simp] theorem embed_ne_default (b : Bool) : embed b ≠ default := by
  intro h
  have he : some b = (none : Option Bool) := congrArg Bank.main h
  cases he

theorem width_le_iff (s : Store) (i : ℕ) :
    width s ≤ i ↔ s.main.length ≤ i ∧ s.aux.length ≤ i ∧
      s.buffer.length ≤ i ∧ s.marks.length ≤ i ∧ ∀ j, (s.work j).length ≤ i := by
  simp only [width, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- No blank column occurs before the right end, and every later column is blank. -/
theorem column_eq_default_iff (s : Store) (i : ℕ) :
    column s i = default ↔ width s ≤ i := by
  simp only [column, show (default : Column) = ⟨none, none, none, none, fun _ => none⟩ from rfl,
    Bank.mk.injEq, funext_iff, List.getElem?_eq_none_iff, width_le_iff]

theorem column_ne_default_iff (s : Store) (i : ℕ) :
    column s i ≠ default ↔ i < width s :=
  (not_congr (column_eq_default_iff s i)).trans (not_le)

private theorem edit_le (a : Edit) {s : Word} {n : ℕ} (h : s.length ≤ n) :
    (a.apply s).length ≤ n + 2 := by
  cases a <;> simp only [Edit.apply, List.length_cons, List.length_tail] <;> omega

private theorem le_edit {a : Edit} {s : Word} {n : ℕ} (h : (a.apply s).length ≤ n) :
    s.length ≤ n + 2 := by
  cases a <;> simp only [Edit.apply, List.length_cons, List.length_tail] at h <;> omega

theorem width_perform (s : Store) (a : Action) :
    width (perform s a) ≤ width s + 2 := by
  obtain ⟨hm, ha, hb, hd, hw⟩ := (width_le_iff s _).mp le_rfl
  exact (width_le_iff _ _).mpr ⟨edit_le a.main hm, edit_le a.aux ha,
    edit_le a.buffer hb, edit_le a.marks hd, fun j => edit_le (a.work j) (hw j)⟩

/-- A single stack edit discards at most two bits. -/
theorem width_le_perform (s : Store) (a : Action) :
    width s ≤ width (perform s a) + 2 := by
  obtain ⟨hm, ha, hb, hd, hw⟩ := (width_le_iff (perform s a) _).mp le_rfl
  simp only [perform] at hm ha hb hd hw
  exact (width_le_iff _ _).mpr
    ⟨le_edit hm, le_edit ha, le_edit hb, le_edit hd, fun j => le_edit (hw j)⟩

/-- A sweep that emits its first blank has already reached blank input. -/
theorem column_default_of_perform {s : Store} {a : Action} {i : ℕ}
    (h : column (perform s a) i = default) : column s (i + 2) = default :=
  (column_eq_default_iff _ _).mpr ((width_le_perform s a).trans
    (Nat.add_le_add_right ((column_eq_default_iff _ _).mp h) _))

@[simp] theorem length_columns (s : Store) : (columns s).length = width s := by
  simp only [columns, List.length_map, List.length_range]

@[simp] theorem getElem_columns (s : Store) (i : ℕ) (hi : i < (columns s).length) :
    (columns s)[i]'hi = column s i := by
  simp only [columns, List.getElem_map, List.getElem_range]

theorem getD_columns (s : Store) (i : ℕ) :
    (columns s).getD i default = column s i := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < (columns s).length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, getElem_columns]
  · rw [List.getElem?_eq_none (le_of_not_gt h), Option.getD_none]
    exact ((column_eq_default_iff s i).mpr (by simpa using h)).symm

theorem mem_columns_ne_default (s : Store) (c : Column) (hc : c ∈ columns s) :
    c ≠ default := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [getElem_columns, column_ne_default_iff]
  simpa only [length_columns] using hi

@[simp] theorem width_io (bs : Word) : width (io bs []) = bs.length := by
  simp [width, io]

theorem column_io (bs : Word) (i : ℕ) :
    column (io bs []) i = (bs.map embed).getD i default := by
  simp only [column, io, List.getElem?_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[i]? <;> rfl

@[simp] theorem columns_io (bs : Word) : columns (io bs []) = bs.map embed := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [getElem_columns, column_io, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

end BinaryPT.SingleTape
