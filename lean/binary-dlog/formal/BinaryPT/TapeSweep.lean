import BinaryPT.TapeControl

/-!
# One stack update on a single tape

After `i` output columns have been written, the left half consists of
those columns in reverse order. The head reads input column `i+2` and
the four preceding columns are in the control window. Reading and
erasing the first two columns fixes this offset throughout the sweep.
-/

namespace BinaryPT.SingleTape

open Turing

section Layout

variable {Γ : Type} [Inhabited Γ]

/-- Existing data to the right of the cursor, including the current cell. -/
private def unread (xs : List Γ) (i : ℕ) := ListBlank.mk (xs.drop i)

/-- Already emitted data, nearest cell first. -/
private def written (ys : List Γ) (i : ℕ) := ListBlank.mk (ys.take i).reverse

private theorem unread_head (xs : List Γ) (i : ℕ) :
    (unread xs i).head = xs.getD i default := by
  rw [unread, ListBlank.head_mk, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases xs.drop i <;> rfl

private theorem unread_tail (xs : List Γ) (i : ℕ) :
    (unread xs i).tail = unread xs (i + 1) := by
  rw [unread, unread, ListBlank.tail_mk, List.tail_drop]

private theorem unread_end {xs : List Γ} {i : ℕ} (h : xs.length ≤ i) :
    unread xs i = default := by
  rw [unread, List.drop_eq_nil_of_le h]
  rfl

private theorem written_cons {ys : List Γ} {i : ℕ} (h : i < ys.length) :
    (written ys i).cons (ys.getD i default) = written ys (i + 1) := by
  rw [written, written, ListBlank.cons_mk, List.getD_eq_getElem _ _ h,
    List.take_succ_eq_append_getElem h, List.reverse_append]
  rfl

private theorem written_end {ys : List Γ} {i : ℕ} (h : ys.length ≤ i) :
    written ys i = ListBlank.mk ys.reverse := by
  rw [written, List.take_of_length_le h]

end Layout

open StackVM

/-- At the start of output column `i`, the input cursor is two cells ahead of the
output index and the control has the corresponding four-column window. -/
private def scanCfg (m : Machine) (q : Option m.Q) (s : Store) (a : Action) (i : ℕ) :
    TM0.Cfg Column (Control m) :=
  ⟨.sweep q a (window s i),
    Tape.mk' (written (columns (perform s a)) i) (unread (columns s) (i + 2))⟩

private theorem begin_scan (m : Machine) (q : m.Q) (s : Store) :
    Steps m 4 ⟨.ready (some q), Tape.mk₁ (columns s)⟩
      (scanCfg m (m.trans q (observe s)).1 s (m.trans q (observe s)).2 0) := by
  have h := start_steps m q (unread (columns s) 0)
  simp only [unread_tail, unread_head, getD_columns, Nat.zero_add, view_column] at h
  exact h

private theorem advance_scan (m : Machine) (q : Option m.Q) (s : Store) (a : Action)
    (i : ℕ) (hi : i < width (perform s a)) :
    Steps m 2 (scanCfg m q s a i) (scanCfg m q s a (i + 1)) := by
  have hn : emit a (window s i) (unread (columns s) (i + 2)).head ≠ default := by
    rw [unread_head, getD_columns, emit_window]
    exact (column_ne_default_iff _ _).mpr hi
  have hw : i < (columns (perform s a)).length := by
    rw [length_columns]
    exact hi
  have h := sweep_steps m q a (window s i) (written (columns (perform s a)) i)
    (unread (columns s) (i + 2)) hn
  rw [unread_head, getD_columns, ← window_succ, emit_window, unread_tail,
    ← getD_columns (perform s a) i, written_cons hw] at h
  exact h

private theorem scan_steps (m : Machine) (q : Option m.Q) (s : Store) (a : Action)
    (i : ℕ) (hi : i ≤ width (perform s a)) :
    Steps m (2 * i) (scanCfg m q s a 0) (scanCfg m q s a i) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero]
    apply Steps.refl
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le hi)).trans (advance_scan m q s a i hi)

/-- At the first blank of the output, the two-cell offset guarantees
that the rest of the input is already blank. This includes empty output. -/
private theorem end_scan (m : Machine) (q : Option m.Q) (s : Store) (a : Action) :
    Steps m (width (perform s a) + 2) (scanCfg m q s a (width (perform s a)))
      ⟨.ready q, Tape.mk₁ (columns (perform s a))⟩ := by
  have hr := width_le_perform s a
  have he := (emit_window s a (width (perform s a))).trans
    ((column_eq_default_iff _ _).mpr le_rfl)
  rw [(column_eq_default_iff _ _).mpr hr] at he
  have h := finish_steps m q a (window s (width (perform s a))) (columns (perform s a))
    he (mem_columns_ne_default _)
  rw [length_columns] at h
  unfold scanCfg
  rw [written_end (length_columns _).le, unread_end ((length_columns _).le.trans hr)]
  exact h

/-- Simulate one nonterminal stack transition. Four steps prepare the
window, two steps produce each output column, and the return to the
left boundary costs the output width plus two steps. -/
theorem simulate_step (m : Machine) (q : m.Q) (s : Store) :
    Steps m (6 + 3 * width (m.step (some q, s)).2)
      ⟨.ready (some q), Tape.mk₁ (columns s)⟩
      ⟨.ready (m.step (some q, s)).1, Tape.mk₁ (columns (m.step (some q, s)).2)⟩ := by
  let v := m.trans q (observe s)
  let w := width (perform s v.2)
  have h := ((begin_scan m q s).trans (scan_steps m v.1 s v.2 w le_rfl)).trans
    (end_scan m v.1 s v.2)
  have he : 4 + 2 * w + (width (perform s v.2) + 2) = 6 + 3 * w := by
    unfold w
    omega
  rw [he] at h
  exact h

end BinaryPT.SingleTape
